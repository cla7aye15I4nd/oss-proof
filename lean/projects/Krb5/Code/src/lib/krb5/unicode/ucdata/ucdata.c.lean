import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibKrb5UnicodeUcdata.Ucdata

open C99

c_tu_begin sourceTU "src/lib/krb5/unicode/ucdata/ucdata.c"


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

c_typedef uint16_t krb5_ui_2;

c_typedef int32_t krb5_int32;

c_typedef uint32_t krb5_ui_4;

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

c_proto int ucisprop(krb5_ui_4 code, krb5_ui_4 mask1, krb5_ui_4 mask2);

c_proto krb5_ui_4 uctoupper(krb5_ui_4 code);

c_proto krb5_ui_4 uctolower(krb5_ui_4 code);

c_proto krb5_ui_4 uctotitle(krb5_ui_4 code);

c_proto int uccomp(krb5_ui_4 node1, krb5_ui_4 node2, krb5_ui_4 * comp);

c_proto int uccomp_hangul(krb5_ui_4 * str, int len);

c_proto int uccanoncomp(krb5_ui_4 * str, int len);

c_proto int ucdecomp(krb5_ui_4 code, krb5_ui_4 * num, krb5_ui_4 * * decomp);

c_proto int uckdecomp(krb5_ui_4 code, krb5_ui_4 * num, krb5_ui_4 * * decomp);

c_proto int ucdecomp_hangul(krb5_ui_4 code, krb5_ui_4 * num, krb5_ui_4 * decomp);

c_proto int uccanondecomp(const krb5_ui_4 * in, int inlen, krb5_ui_4 * * out, int * outlen);

c_proto int uccompatdecomp(const krb5_ui_4 * in, int inlen, krb5_ui_4 * * out, int * outlen);

c_proto krb5_ui_4 uccombining_class(krb5_ui_4 code);

c_struct ucnumber {
  int numerator;
  int denominator;
};

c_proto int ucnumber_lookup(krb5_ui_4 code, struct ucnumber * num);

c_proto int ucdigit_lookup(krb5_ui_4 code, int * digit);

c_proto struct ucnumber ucgetnumber(krb5_ui_4 code);

c_proto int ucgetdigit(krb5_ui_4 code);

c_proto int ucdata_load(char * paths, int mask);

c_proto void ucdata_unload(int mask);

c_proto int ucdata_reload(char * paths, int mask);

c_global static const krb5_ui_4 _ucprop_size = 50;

c_global static const krb5_ui_2 _ucprop_offsets[52] = {
  0, 208, 312, 320, 362, 374, 414, 428,
  430, 432, 436, 460, 462, 65535, 468, 1306,
  2146, 2166, 2206, 2610, 2624, 2648, 2776, 2900,
  3040, 3156, 3178, 3222, 3430, 4078, 4106, 4128,
  4132, 4180, 4184, 4206, 4216, 4222, 4238, 4672,
  65535, 65535, 65535, 65535, 65535, 65535, 5096, 5860,
  5870, 5878, 5920, 0
};

c_global static const krb5_ui_4 _ucprop_ranges[5920] = {
  768, 847, 864, 879, 1155, 1158, 1425, 1441,
  1443, 1465, 1467, 1469, 1471, 1471, 1473, 1474,
  1476, 1476, 1611, 1621, 1648, 1648, 1750, 1756,
  1759, 1764, 1767, 1768, 1770, 1773, 1809, 1809,
  1840, 1866, 1958, 1968, 2305, 2306, 2364, 2364,
  2369, 2376, 2381, 2381, 2385, 2388, 2402, 2403,
  2433, 2433, 2492, 2492, 2497, 2500, 2509, 2509,
  2530, 2531, 2562, 2562, 2620, 2620, 2625, 2626,
  2631, 2632, 2635, 2637, 2672, 2673, 2689, 2690,
  2748, 2748, 2753, 2757, 2759, 2760, 2765, 2765,
  2817, 2817, 2876, 2876, 2879, 2879, 2881, 2883,
  2893, 2893, 2902, 2902, 2946, 2946, 3008, 3008,
  3021, 3021, 3134, 3136, 3142, 3144, 3146, 3149,
  3157, 3158, 3263, 3263, 3270, 3270, 3276, 3277,
  3393, 3395, 3405, 3405, 3530, 3530, 3538, 3540,
  3542, 3542, 3633, 3633, 3636, 3642, 3655, 3662,
  3761, 3761, 3764, 3769, 3771, 3772, 3784, 3789,
  3864, 3865, 3893, 3893, 3895, 3895, 3897, 3897,
  3953, 3966, 3968, 3972, 3974, 3975, 3984, 3991,
  3993, 4028, 4038, 4038, 4141, 4144, 4146, 4146,
  4150, 4151, 4153, 4153, 4184, 4185, 5906, 5908,
  5938, 5940, 5970, 5971, 6002, 6003, 6071, 6077,
  6086, 6086, 6089, 6099, 6155, 6157, 6313, 6313,
  8400, 8412, 8417, 8417, 8421, 8426, 12330, 12335,
  12441, 12442, 64286, 64286, 65024, 65039, 65056, 65059,
  119143, 119145, 119163, 119170, 119173, 119179, 119210, 119213,
  2307, 2307, 2366, 2368, 2377, 2380, 2434, 2435,
  2494, 2496, 2503, 2504, 2507, 2508, 2519, 2519,
  2622, 2624, 2691, 2691, 2750, 2752, 2761, 2761,
  2763, 2764, 2818, 2819, 2878, 2878, 2880, 2880,
  2887, 2888, 2891, 2892, 2903, 2903, 3006, 3007,
  3009, 3010, 3014, 3016, 3018, 3020, 3031, 3031,
  3073, 3075, 3137, 3140, 3202, 3203, 3262, 3262,
  3264, 3268, 3271, 3272, 3274, 3275, 3285, 3286,
  3330, 3331, 3390, 3392, 3398, 3400, 3402, 3404,
  3415, 3415, 3458, 3459, 3535, 3537, 3544, 3551,
  3570, 3571, 3902, 3903, 3967, 3967, 4140, 4140,
  4145, 4145, 4152, 4152, 4182, 4183, 6068, 6070,
  6078, 6085, 6087, 6088, 119141, 119142, 119149, 119154,
  1160, 1161, 1758, 1758, 8413, 8416, 8418, 8420,
  48, 57, 1632, 1641, 1776, 1785, 2406, 2415,
  2534, 2543, 2662, 2671, 2790, 2799, 2918, 2927,
  3047, 3055, 3174, 3183, 3302, 3311, 3430, 3439,
  3664, 3673, 3792, 3801, 3872, 3881, 4160, 4169,
  4969, 4977, 6112, 6121, 6160, 6169, 65296, 65305,
  120782, 120831, 5870, 5872, 8544, 8579, 12295, 12295,
  12321, 12329, 12344, 12346, 66378, 66378, 178, 179,
  185, 185, 188, 190, 2548, 2553, 3056, 3058,
  3882, 3891, 4978, 4988, 8304, 8304, 8308, 8313,
  8320, 8329, 8531, 8543, 9312, 9371, 9450, 9470,
  10102, 10131, 12690, 12693, 12832, 12841, 12881, 12895,
  12928, 12937, 12977, 12991, 66336, 66339, 32, 32,
  160, 160, 5760, 5760, 8192, 8203, 8239, 8239,
  8287, 8287, 12288, 12288, 8232, 8232, 8233, 8233,
  0, 31, 127, 159, 1757, 1757, 1807, 1807,
  6158, 6158, 8204, 8207, 8234, 8238, 8288, 8291,
  8298, 8303, 65279, 65279, 65529, 65531, 119155, 119162,
  917505, 917505, 917536, 917631, 65536, 1114111, 57344, 63743,
  983040, 1048573, 1048576, 1114109, 65, 90, 192, 214,
  216, 222, 256, 256, 258, 258, 260, 260,
  262, 262, 264, 264, 266, 266, 268, 268,
  270, 270, 272, 272, 274, 274, 276, 276,
  278, 278, 280, 280, 282, 282, 284, 284,
  286, 286, 288, 288, 290, 290, 292, 292,
  294, 294, 296, 296, 298, 298, 300, 300,
  302, 302, 304, 304, 306, 306, 308, 308,
  310, 310, 313, 313, 315, 315, 317, 317,
  319, 319, 321, 321, 323, 323, 325, 325,
  327, 327, 330, 330, 332, 332, 334, 334,
  336, 336, 338, 338, 340, 340, 342, 342,
  344, 344, 346, 346, 348, 348, 350, 350,
  352, 352, 354, 354, 356, 356, 358, 358,
  360, 360, 362, 362, 364, 364, 366, 366,
  368, 368, 370, 370, 372, 372, 374, 374,
  376, 377, 379, 379, 381, 381, 385, 386,
  388, 388, 390, 391, 393, 395, 398, 401,
  403, 404, 406, 408, 412, 413, 415, 416,
  418, 418, 420, 420, 422, 423, 425, 425,
  428, 428, 430, 431, 433, 435, 437, 437,
  439, 440, 444, 444, 452, 452, 455, 455,
  458, 458, 461, 461, 463, 463, 465, 465,
  467, 467, 469, 469, 471, 471, 473, 473,
  475, 475, 478, 478, 480, 480, 482, 482,
  484, 484, 486, 486, 488, 488, 490, 490,
  492, 492, 494, 494, 497, 497, 500, 500,
  502, 504, 506, 506, 508, 508, 510, 510,
  512, 512, 514, 514, 516, 516, 518, 518,
  520, 520, 522, 522, 524, 524, 526, 526,
  528, 528, 530, 530, 532, 532, 534, 534,
  536, 536, 538, 538, 540, 540, 542, 542,
  544, 544, 546, 546, 548, 548, 550, 550,
  552, 552, 554, 554, 556, 556, 558, 558,
  560, 560, 562, 562, 902, 902, 904, 906,
  908, 908, 910, 911, 913, 929, 931, 939,
  978, 980, 984, 984, 986, 986, 988, 988,
  990, 990, 992, 992, 994, 994, 996, 996,
  998, 998, 1000, 1000, 1002, 1002, 1004, 1004,
  1006, 1006, 1012, 1012, 1024, 1071, 1120, 1120,
  1122, 1122, 1124, 1124, 1126, 1126, 1128, 1128,
  1130, 1130, 1132, 1132, 1134, 1134, 1136, 1136,
  1138, 1138, 1140, 1140, 1142, 1142, 1144, 1144,
  1146, 1146, 1148, 1148, 1150, 1150, 1152, 1152,
  1162, 1162, 1164, 1164, 1166, 1166, 1168, 1168,
  1170, 1170, 1172, 1172, 1174, 1174, 1176, 1176,
  1178, 1178, 1180, 1180, 1182, 1182, 1184, 1184,
  1186, 1186, 1188, 1188, 1190, 1190, 1192, 1192,
  1194, 1194, 1196, 1196, 1198, 1198, 1200, 1200,
  1202, 1202, 1204, 1204, 1206, 1206, 1208, 1208,
  1210, 1210, 1212, 1212, 1214, 1214, 1216, 1217,
  1219, 1219, 1221, 1221, 1223, 1223, 1225, 1225,
  1227, 1227, 1229, 1229, 1232, 1232, 1234, 1234,
  1236, 1236, 1238, 1238, 1240, 1240, 1242, 1242,
  1244, 1244, 1246, 1246, 1248, 1248, 1250, 1250,
  1252, 1252, 1254, 1254, 1256, 1256, 1258, 1258,
  1260, 1260, 1262, 1262, 1264, 1264, 1266, 1266,
  1268, 1268, 1272, 1272, 1280, 1280, 1282, 1282,
  1284, 1284, 1286, 1286, 1288, 1288, 1290, 1290,
  1292, 1292, 1294, 1294, 1329, 1366, 4256, 4293,
  7680, 7680, 7682, 7682, 7684, 7684, 7686, 7686,
  7688, 7688, 7690, 7690, 7692, 7692, 7694, 7694,
  7696, 7696, 7698, 7698, 7700, 7700, 7702, 7702,
  7704, 7704, 7706, 7706, 7708, 7708, 7710, 7710,
  7712, 7712, 7714, 7714, 7716, 7716, 7718, 7718,
  7720, 7720, 7722, 7722, 7724, 7724, 7726, 7726,
  7728, 7728, 7730, 7730, 7732, 7732, 7734, 7734,
  7736, 7736, 7738, 7738, 7740, 7740, 7742, 7742,
  7744, 7744, 7746, 7746, 7748, 7748, 7750, 7750,
  7752, 7752, 7754, 7754, 7756, 7756, 7758, 7758,
  7760, 7760, 7762, 7762, 7764, 7764, 7766, 7766,
  7768, 7768, 7770, 7770, 7772, 7772, 7774, 7774,
  7776, 7776, 7778, 7778, 7780, 7780, 7782, 7782,
  7784, 7784, 7786, 7786, 7788, 7788, 7790, 7790,
  7792, 7792, 7794, 7794, 7796, 7796, 7798, 7798,
  7800, 7800, 7802, 7802, 7804, 7804, 7806, 7806,
  7808, 7808, 7810, 7810, 7812, 7812, 7814, 7814,
  7816, 7816, 7818, 7818, 7820, 7820, 7822, 7822,
  7824, 7824, 7826, 7826, 7828, 7828, 7840, 7840,
  7842, 7842, 7844, 7844, 7846, 7846, 7848, 7848,
  7850, 7850, 7852, 7852, 7854, 7854, 7856, 7856,
  7858, 7858, 7860, 7860, 7862, 7862, 7864, 7864,
  7866, 7866, 7868, 7868, 7870, 7870, 7872, 7872,
  7874, 7874, 7876, 7876, 7878, 7878, 7880, 7880,
  7882, 7882, 7884, 7884, 7886, 7886, 7888, 7888,
  7890, 7890, 7892, 7892, 7894, 7894, 7896, 7896,
  7898, 7898, 7900, 7900, 7902, 7902, 7904, 7904,
  7906, 7906, 7908, 7908, 7910, 7910, 7912, 7912,
  7914, 7914, 7916, 7916, 7918, 7918, 7920, 7920,
  7922, 7922, 7924, 7924, 7926, 7926, 7928, 7928,
  7944, 7951, 7960, 7965, 7976, 7983, 7992, 7999,
  8008, 8013, 8025, 8025, 8027, 8027, 8029, 8029,
  8031, 8031, 8040, 8047, 8120, 8123, 8136, 8139,
  8152, 8155, 8168, 8172, 8184, 8187, 8450, 8450,
  8455, 8455, 8459, 8461, 8464, 8466, 8469, 8469,
  8473, 8477, 8484, 8484, 8486, 8486, 8488, 8488,
  8490, 8493, 8496, 8497, 8499, 8499, 8510, 8511,
  8517, 8517, 65313, 65338, 66560, 66597, 119808, 119833,
  119860, 119885, 119912, 119937, 119964, 119964, 119966, 119967,
  119970, 119970, 119973, 119974, 119977, 119980, 119982, 119989,
  120016, 120041, 120068, 120069, 120071, 120074, 120077, 120084,
  120086, 120092, 120120, 120121, 120123, 120126, 120128, 120132,
  120134, 120134, 120138, 120144, 120172, 120197, 120224, 120249,
  120276, 120301, 120328, 120353, 120380, 120405, 120432, 120457,
  120488, 120512, 120546, 120570, 120604, 120628, 120662, 120686,
  120720, 120744, 97, 122, 170, 170, 181, 181,
  186, 186, 223, 246, 248, 255, 257, 257,
  259, 259, 261, 261, 263, 263, 265, 265,
  267, 267, 269, 269, 271, 271, 273, 273,
  275, 275, 277, 277, 279, 279, 281, 281,
  283, 283, 285, 285, 287, 287, 289, 289,
  291, 291, 293, 293, 295, 295, 297, 297,
  299, 299, 301, 301, 303, 303, 305, 305,
  307, 307, 309, 309, 311, 312, 314, 314,
  316, 316, 318, 318, 320, 320, 322, 322,
  324, 324, 326, 326, 328, 329, 331, 331,
  333, 333, 335, 335, 337, 337, 339, 339,
  341, 341, 343, 343, 345, 345, 347, 347,
  349, 349, 351, 351, 353, 353, 355, 355,
  357, 357, 359, 359, 361, 361, 363, 363,
  365, 365, 367, 367, 369, 369, 371, 371,
  373, 373, 375, 375, 378, 378, 380, 380,
  382, 384, 387, 387, 389, 389, 392, 392,
  396, 397, 402, 402, 405, 405, 409, 411,
  414, 414, 417, 417, 419, 419, 421, 421,
  424, 424, 426, 427, 429, 429, 432, 432,
  436, 436, 438, 438, 441, 442, 445, 447,
  454, 454, 457, 457, 460, 460, 462, 462,
  464, 464, 466, 466, 468, 468, 470, 470,
  472, 472, 474, 474, 476, 477, 479, 479,
  481, 481, 483, 483, 485, 485, 487, 487,
  489, 489, 491, 491, 493, 493, 495, 496,
  499, 499, 501, 501, 505, 505, 507, 507,
  509, 509, 511, 511, 513, 513, 515, 515,
  517, 517, 519, 519, 521, 521, 523, 523,
  525, 525, 527, 527, 529, 529, 531, 531,
  533, 533, 535, 535, 537, 537, 539, 539,
  541, 541, 543, 543, 547, 547, 549, 549,
  551, 551, 553, 553, 555, 555, 557, 557,
  559, 559, 561, 561, 563, 563, 592, 685,
  912, 912, 940, 974, 976, 977, 981, 983,
  985, 985, 987, 987, 989, 989, 991, 991,
  993, 993, 995, 995, 997, 997, 999, 999,
  1001, 1001, 1003, 1003, 1005, 1005, 1007, 1011,
  1013, 1013, 1072, 1119, 1121, 1121, 1123, 1123,
  1125, 1125, 1127, 1127, 1129, 1129, 1131, 1131,
  1133, 1133, 1135, 1135, 1137, 1137, 1139, 1139,
  1141, 1141, 1143, 1143, 1145, 1145, 1147, 1147,
  1149, 1149, 1151, 1151, 1153, 1153, 1163, 1163,
  1165, 1165, 1167, 1167, 1169, 1169, 1171, 1171,
  1173, 1173, 1175, 1175, 1177, 1177, 1179, 1179,
  1181, 1181, 1183, 1183, 1185, 1185, 1187, 1187,
  1189, 1189, 1191, 1191, 1193, 1193, 1195, 1195,
  1197, 1197, 1199, 1199, 1201, 1201, 1203, 1203,
  1205, 1205, 1207, 1207, 1209, 1209, 1211, 1211,
  1213, 1213, 1215, 1215, 1218, 1218, 1220, 1220,
  1222, 1222, 1224, 1224, 1226, 1226, 1228, 1228,
  1230, 1230, 1233, 1233, 1235, 1235, 1237, 1237,
  1239, 1239, 1241, 1241, 1243, 1243, 1245, 1245,
  1247, 1247, 1249, 1249, 1251, 1251, 1253, 1253,
  1255, 1255, 1257, 1257, 1259, 1259, 1261, 1261,
  1263, 1263, 1265, 1265, 1267, 1267, 1269, 1269,
  1273, 1273, 1281, 1281, 1283, 1283, 1285, 1285,
  1287, 1287, 1289, 1289, 1291, 1291, 1293, 1293,
  1295, 1295, 1377, 1415, 7681, 7681, 7683, 7683,
  7685, 7685, 7687, 7687, 7689, 7689, 7691, 7691,
  7693, 7693, 7695, 7695, 7697, 7697, 7699, 7699,
  7701, 7701, 7703, 7703, 7705, 7705, 7707, 7707,
  7709, 7709, 7711, 7711, 7713, 7713, 7715, 7715,
  7717, 7717, 7719, 7719, 7721, 7721, 7723, 7723,
  7725, 7725, 7727, 7727, 7729, 7729, 7731, 7731,
  7733, 7733, 7735, 7735, 7737, 7737, 7739, 7739,
  7741, 7741, 7743, 7743, 7745, 7745, 7747, 7747,
  7749, 7749, 7751, 7751, 7753, 7753, 7755, 7755,
  7757, 7757, 7759, 7759, 7761, 7761, 7763, 7763,
  7765, 7765, 7767, 7767, 7769, 7769, 7771, 7771,
  7773, 7773, 7775, 7775, 7777, 7777, 7779, 7779,
  7781, 7781, 7783, 7783, 7785, 7785, 7787, 7787,
  7789, 7789, 7791, 7791, 7793, 7793, 7795, 7795,
  7797, 7797, 7799, 7799, 7801, 7801, 7803, 7803,
  7805, 7805, 7807, 7807, 7809, 7809, 7811, 7811,
  7813, 7813, 7815, 7815, 7817, 7817, 7819, 7819,
  7821, 7821, 7823, 7823, 7825, 7825, 7827, 7827,
  7829, 7835, 7841, 7841, 7843, 7843, 7845, 7845,
  7847, 7847, 7849, 7849, 7851, 7851, 7853, 7853,
  7855, 7855, 7857, 7857, 7859, 7859, 7861, 7861,
  7863, 7863, 7865, 7865, 7867, 7867, 7869, 7869,
  7871, 7871, 7873, 7873, 7875, 7875, 7877, 7877,
  7879, 7879, 7881, 7881, 7883, 7883, 7885, 7885,
  7887, 7887, 7889, 7889, 7891, 7891, 7893, 7893,
  7895, 7895, 7897, 7897, 7899, 7899, 7901, 7901,
  7903, 7903, 7905, 7905, 7907, 7907, 7909, 7909,
  7911, 7911, 7913, 7913, 7915, 7915, 7917, 7917,
  7919, 7919, 7921, 7921, 7923, 7923, 7925, 7925,
  7927, 7927, 7929, 7929, 7936, 7943, 7952, 7957,
  7968, 7975, 7984, 7991, 8000, 8005, 8016, 8023,
  8032, 8039, 8048, 8061, 8064, 8071, 8080, 8087,
  8096, 8103, 8112, 8116, 8118, 8119, 8126, 8126,
  8130, 8132, 8134, 8135, 8144, 8147, 8150, 8151,
  8160, 8167, 8178, 8180, 8182, 8183, 8305, 8305,
  8319, 8319, 8458, 8458, 8462, 8463, 8467, 8467,
  8495, 8495, 8500, 8500, 8505, 8505, 8509, 8509,
  8518, 8521, 64256, 64262, 64275, 64279, 65345, 65370,
  66600, 66637, 119834, 119859, 119886, 119892, 119894, 119911,
  119938, 119963, 119990, 119993, 119995, 119995, 119997, 120000,
  120002, 120003, 120005, 120015, 120042, 120067, 120094, 120119,
  120146, 120171, 120198, 120223, 120250, 120275, 120302, 120327,
  120354, 120379, 120406, 120431, 120458, 120483, 120514, 120538,
  120540, 120545, 120572, 120596, 120598, 120603, 120630, 120654,
  120656, 120661, 120688, 120712, 120714, 120719, 120746, 120770,
  120772, 120777, 453, 453, 456, 456, 459, 459,
  498, 498, 8072, 8079, 8088, 8095, 8104, 8111,
  8124, 8124, 8140, 8140, 8188, 8188, 688, 696,
  699, 705, 720, 721, 736, 740, 750, 750,
  890, 890, 1369, 1369, 1600, 1600, 1765, 1766,
  3654, 3654, 3782, 3782, 6103, 6103, 6211, 6211,
  12293, 12293, 12337, 12341, 12347, 12347, 12445, 12446,
  12540, 12542, 65392, 65392, 65438, 65439, 443, 443,
  448, 451, 1488, 1514, 1520, 1522, 1569, 1594,
  1601, 1610, 1646, 1647, 1649, 1747, 1749, 1749,
  1786, 1788, 1808, 1808, 1810, 1836, 1920, 1957,
  1969, 1969, 2309, 2361, 2365, 2365, 2384, 2384,
  2392, 2401, 2437, 2444, 2447, 2448, 2451, 2472,
  2474, 2480, 2482, 2482, 2486, 2489, 2524, 2525,
  2527, 2529, 2544, 2545, 2565, 2570, 2575, 2576,
  2579, 2600, 2602, 2608, 2610, 2611, 2613, 2614,
  2616, 2617, 2649, 2652, 2654, 2654, 2674, 2676,
  2693, 2699, 2701, 2701, 2703, 2705, 2707, 2728,
  2730, 2736, 2738, 2739, 2741, 2745, 2749, 2749,
  2768, 2768, 2784, 2784, 2821, 2828, 2831, 2832,
  2835, 2856, 2858, 2864, 2866, 2867, 2870, 2873,
  2877, 2877, 2908, 2909, 2911, 2913, 2947, 2947,
  2949, 2954, 2958, 2960, 2962, 2965, 2969, 2970,
  2972, 2972, 2974, 2975, 2979, 2980, 2984, 2986,
  2990, 2997, 2999, 3001, 3077, 3084, 3086, 3088,
  3090, 3112, 3114, 3123, 3125, 3129, 3168, 3169,
  3205, 3212, 3214, 3216, 3218, 3240, 3242, 3251,
  3253, 3257, 3294, 3294, 3296, 3297, 3333, 3340,
  3342, 3344, 3346, 3368, 3370, 3385, 3424, 3425,
  3461, 3478, 3482, 3505, 3507, 3515, 3517, 3517,
  3520, 3526, 3585, 3632, 3634, 3635, 3648, 3653,
  3713, 3714, 3716, 3716, 3719, 3720, 3722, 3722,
  3725, 3725, 3732, 3735, 3737, 3743, 3745, 3747,
  3749, 3749, 3751, 3751, 3754, 3755, 3757, 3760,
  3762, 3763, 3773, 3773, 3776, 3780, 3804, 3805,
  3840, 3840, 3904, 3911, 3913, 3946, 3976, 3979,
  4096, 4129, 4131, 4135, 4137, 4138, 4176, 4181,
  4304, 4344, 4352, 4441, 4447, 4514, 4520, 4601,
  4608, 4614, 4616, 4678, 4680, 4680, 4682, 4685,
  4688, 4694, 4696, 4696, 4698, 4701, 4704, 4742,
  4744, 4744, 4746, 4749, 4752, 4782, 4784, 4784,
  4786, 4789, 4792, 4798, 4800, 4800, 4802, 4805,
  4808, 4814, 4816, 4822, 4824, 4846, 4848, 4878,
  4880, 4880, 4882, 4885, 4888, 4894, 4896, 4934,
  4936, 4954, 5024, 5108, 5121, 5740, 5743, 5750,
  5761, 5786, 5792, 5866, 5888, 5900, 5902, 5905,
  5920, 5937, 5952, 5969, 5984, 5996, 5998, 6000,
  6016, 6067, 6108, 6108, 6176, 6210, 6212, 6263,
  6272, 6312, 8501, 8504, 12294, 12294, 12348, 12348,
  12353, 12438, 12447, 12447, 12449, 12538, 12543, 12543,
  12549, 12588, 12593, 12686, 12704, 12727, 12784, 12799,
  13312, 19893, 19968, 42124, 44032, 55203, 63744, 64255,
  64285, 64285, 64287, 64296, 64298, 64310, 64312, 64316,
  64318, 64318, 64320, 64321, 64323, 64324, 64326, 64433,
  64467, 64829, 64848, 64911, 64914, 64967, 65008, 65019,
  65136, 65140, 65142, 65276, 65382, 65391, 65393, 65437,
  65440, 65470, 65474, 65479, 65482, 65487, 65490, 65495,
  65498, 65500, 66304, 66334, 66352, 66377, 131072, 173782,
  194560, 195101, 95, 95, 8255, 8256, 12539, 12539,
  65075, 65076, 65101, 65103, 65343, 65343, 65381, 65381,
  45, 45, 173, 173, 1418, 1418, 6150, 6150,
  8208, 8213, 12316, 12316, 12336, 12336, 12448, 12448,
  65073, 65074, 65112, 65112, 65123, 65123, 65293, 65293,
  40, 40, 91, 91, 123, 123, 3898, 3898,
  3900, 3900, 5787, 5787, 8218, 8218, 8222, 8222,
  8261, 8261, 8317, 8317, 8333, 8333, 9001, 9001,
  9140, 9140, 10088, 10088, 10090, 10090, 10092, 10092,
  10094, 10094, 10096, 10096, 10098, 10098, 10100, 10100,
  10214, 10214, 10216, 10216, 10218, 10218, 10627, 10627,
  10629, 10629, 10631, 10631, 10633, 10633, 10635, 10635,
  10637, 10637, 10639, 10639, 10641, 10641, 10643, 10643,
  10645, 10645, 10647, 10647, 10712, 10712, 10714, 10714,
  10748, 10748, 12296, 12296, 12298, 12298, 12300, 12300,
  12302, 12302, 12304, 12304, 12308, 12308, 12310, 12310,
  12312, 12312, 12314, 12314, 12317, 12317, 64830, 64830,
  65077, 65077, 65079, 65079, 65081, 65081, 65083, 65083,
  65085, 65085, 65087, 65087, 65089, 65089, 65091, 65091,
  65113, 65113, 65115, 65115, 65117, 65117, 65288, 65288,
  65339, 65339, 65371, 65371, 65375, 65375, 65378, 65378,
  41, 41, 93, 93, 125, 125, 3899, 3899,
  3901, 3901, 5788, 5788, 8262, 8262, 8318, 8318,
  8334, 8334, 9002, 9002, 9141, 9141, 10089, 10089,
  10091, 10091, 10093, 10093, 10095, 10095, 10097, 10097,
  10099, 10099, 10101, 10101, 10215, 10215, 10217, 10217,
  10219, 10219, 10628, 10628, 10630, 10630, 10632, 10632,
  10634, 10634, 10636, 10636, 10638, 10638, 10640, 10640,
  10642, 10642, 10644, 10644, 10646, 10646, 10648, 10648,
  10713, 10713, 10715, 10715, 10749, 10749, 12297, 12297,
  12299, 12299, 12301, 12301, 12303, 12303, 12305, 12305,
  12309, 12309, 12311, 12311, 12313, 12313, 12315, 12315,
  12318, 12319, 64831, 64831, 65078, 65078, 65080, 65080,
  65082, 65082, 65084, 65084, 65086, 65086, 65088, 65088,
  65090, 65090, 65092, 65092, 65114, 65114, 65116, 65116,
  65118, 65118, 65289, 65289, 65341, 65341, 65373, 65373,
  65376, 65376, 65379, 65379, 33, 35, 37, 39,
  42, 42, 44, 44, 46, 47, 58, 59,
  63, 64, 92, 92, 161, 161, 183, 183,
  191, 191, 894, 894, 903, 903, 1370, 1375,
  1417, 1417, 1470, 1470, 1472, 1472, 1475, 1475,
  1523, 1524, 1548, 1548, 1563, 1563, 1567, 1567,
  1642, 1645, 1748, 1748, 1792, 1805, 2404, 2405,
  2416, 2416, 3572, 3572, 3663, 3663, 3674, 3675,
  3844, 3858, 3973, 3973, 4170, 4175, 4347, 4347,
  4961, 4968, 5741, 5742, 5867, 5869, 5941, 5942,
  6100, 6102, 6104, 6106, 6144, 6149, 6151, 6154,
  8214, 8215, 8224, 8231, 8240, 8248, 8251, 8254,
  8257, 8259, 8263, 8273, 8279, 8279, 9142, 9142,
  12289, 12291, 12349, 12349, 65072, 65072, 65093, 65094,
  65097, 65100, 65104, 65106, 65108, 65111, 65119, 65121,
  65128, 65128, 65130, 65131, 65281, 65283, 65285, 65287,
  65290, 65290, 65292, 65292, 65294, 65295, 65306, 65307,
  65311, 65312, 65340, 65340, 65377, 65377, 65380, 65380,
  43, 43, 60, 62, 124, 124, 126, 126,
  172, 172, 177, 177, 215, 215, 247, 247,
  1014, 1014, 8260, 8260, 8274, 8274, 8314, 8316,
  8330, 8332, 8512, 8516, 8523, 8523, 8592, 8596,
  8602, 8603, 8608, 8608, 8611, 8611, 8614, 8614,
  8622, 8622, 8654, 8655, 8658, 8658, 8660, 8660,
  8692, 8959, 8968, 8971, 8992, 8993, 9084, 9084,
  9115, 9139, 9655, 9655, 9665, 9665, 9720, 9727,
  9839, 9839, 10192, 10213, 10224, 10239, 10496, 10626,
  10649, 10711, 10716, 10747, 10750, 11007, 64297, 64297,
  65122, 65122, 65124, 65126, 65291, 65291, 65308, 65310,
  65372, 65372, 65374, 65374, 65506, 65506, 65513, 65516,
  120513, 120513, 120539, 120539, 120571, 120571, 120597, 120597,
  120629, 120629, 120655, 120655, 120687, 120687, 120713, 120713,
  120745, 120745, 120771, 120771, 36, 36, 162, 165,
  2546, 2547, 3647, 3647, 6107, 6107, 8352, 8369,
  65020, 65020, 65129, 65129, 65284, 65284, 65504, 65505,
  65509, 65510, 94, 94, 96, 96, 168, 168,
  175, 175, 180, 180, 184, 184, 697, 698,
  706, 719, 722, 735, 741, 749, 884, 885,
  900, 901, 8125, 8125, 8127, 8129, 8141, 8143,
  8157, 8159, 8173, 8175, 8189, 8190, 12443, 12444,
  65342, 65342, 65344, 65344, 65507, 65507, 166, 167,
  169, 169, 174, 174, 176, 176, 182, 182,
  1154, 1154, 1769, 1769, 1789, 1790, 2554, 2554,
  2928, 2928, 3841, 3843, 3859, 3863, 3866, 3871,
  3892, 3892, 3894, 3894, 3896, 3896, 4030, 4037,
  4039, 4044, 4047, 4047, 8448, 8449, 8451, 8454,
  8456, 8457, 8468, 8468, 8470, 8472, 8478, 8483,
  8485, 8485, 8487, 8487, 8489, 8489, 8494, 8494,
  8498, 8498, 8506, 8506, 8522, 8522, 8597, 8601,
  8604, 8607, 8609, 8610, 8612, 8613, 8615, 8621,
  8623, 8653, 8656, 8657, 8659, 8659, 8661, 8691,
  8960, 8967, 8972, 8991, 8994, 9000, 9003, 9083,
  9085, 9114, 9143, 9166, 9216, 9254, 9280, 9290,
  9372, 9449, 9472, 9654, 9656, 9664, 9666, 9719,
  9728, 9747, 9750, 9751, 9753, 9838, 9840, 9853,
  9856, 9865, 9985, 9988, 9990, 9993, 9996, 10023,
  10025, 10059, 10061, 10061, 10063, 10066, 10070, 10070,
  10072, 10078, 10081, 10087, 10132, 10132, 10136, 10159,
  10161, 10174, 10240, 10495, 11904, 11929, 11931, 12019,
  12032, 12245, 12272, 12283, 12292, 12292, 12306, 12307,
  12320, 12320, 12342, 12343, 12350, 12351, 12688, 12689,
  12694, 12703, 12800, 12828, 12842, 12867, 12896, 12923,
  12927, 12927, 12938, 12976, 12992, 13003, 13008, 13054,
  13056, 13174, 13179, 13277, 13280, 13310, 42128, 42182,
  65508, 65508, 65512, 65512, 65517, 65518, 65532, 65533,
  118784, 119029, 119040, 119078, 119082, 119140, 119146, 119148,
  119171, 119172, 119180, 119209, 119214, 119261, 65, 90,
  97, 122, 170, 170, 181, 181, 186, 186,
  192, 214, 216, 246, 248, 544, 546, 563,
  592, 685, 688, 696, 699, 705, 720, 721,
  736, 740, 750, 750, 890, 890, 902, 902,
  904, 906, 908, 908, 910, 929, 931, 974,
  976, 1013, 1024, 1154, 1162, 1230, 1232, 1269,
  1272, 1273, 1280, 1295, 1329, 1366, 1369, 1375,
  1377, 1415, 1417, 1417, 2307, 2307, 2309, 2361,
  2365, 2368, 2377, 2380, 2384, 2384, 2392, 2401,
  2404, 2416, 2434, 2435, 2437, 2444, 2447, 2448,
  2451, 2472, 2474, 2480, 2482, 2482, 2486, 2489,
  2494, 2496, 2503, 2504, 2507, 2508, 2519, 2519,
  2524, 2525, 2527, 2529, 2534, 2545, 2548, 2554,
  2565, 2570, 2575, 2576, 2579, 2600, 2602, 2608,
  2610, 2611, 2613, 2614, 2616, 2617, 2622, 2624,
  2649, 2652, 2654, 2654, 2662, 2671, 2674, 2676,
  2691, 2691, 2693, 2699, 2701, 2701, 2703, 2705,
  2707, 2728, 2730, 2736, 2738, 2739, 2741, 2745,
  2749, 2752, 2761, 2761, 2763, 2764, 2768, 2768,
  2784, 2784, 2790, 2799, 2818, 2819, 2821, 2828,
  2831, 2832, 2835, 2856, 2858, 2864, 2866, 2867,
  2870, 2873, 2877, 2878, 2880, 2880, 2887, 2888,
  2891, 2892, 2903, 2903, 2908, 2909, 2911, 2913,
  2918, 2928, 2947, 2947, 2949, 2954, 2958, 2960,
  2962, 2965, 2969, 2970, 2972, 2972, 2974, 2975,
  2979, 2980, 2984, 2986, 2990, 2997, 2999, 3001,
  3006, 3007, 3009, 3010, 3014, 3016, 3018, 3020,
  3031, 3031, 3047, 3058, 3073, 3075, 3077, 3084,
  3086, 3088, 3090, 3112, 3114, 3123, 3125, 3129,
  3137, 3140, 3168, 3169, 3174, 3183, 3202, 3203,
  3205, 3212, 3214, 3216, 3218, 3240, 3242, 3251,
  3253, 3257, 3262, 3262, 3264, 3268, 3271, 3272,
  3274, 3275, 3285, 3286, 3294, 3294, 3296, 3297,
  3302, 3311, 3330, 3331, 3333, 3340, 3342, 3344,
  3346, 3368, 3370, 3385, 3390, 3392, 3398, 3400,
  3402, 3404, 3415, 3415, 3424, 3425, 3430, 3439,
  3458, 3459, 3461, 3478, 3482, 3505, 3507, 3515,
  3517, 3517, 3520, 3526, 3535, 3537, 3544, 3551,
  3570, 3572, 3585, 3632, 3634, 3635, 3648, 3654,
  3663, 3675, 3713, 3714, 3716, 3716, 3719, 3720,
  3722, 3722, 3725, 3725, 3732, 3735, 3737, 3743,
  3745, 3747, 3749, 3749, 3751, 3751, 3754, 3755,
  3757, 3760, 3762, 3763, 3773, 3773, 3776, 3780,
  3782, 3782, 3792, 3801, 3804, 3805, 3840, 3863,
  3866, 3892, 3894, 3894, 3896, 3896, 3902, 3911,
  3913, 3946, 3967, 3967, 3973, 3973, 3976, 3979,
  4030, 4037, 4039, 4044, 4047, 4047, 4096, 4129,
  4131, 4135, 4137, 4138, 4140, 4140, 4145, 4145,
  4152, 4152, 4160, 4183, 4256, 4293, 4304, 4344,
  4347, 4347, 4352, 4441, 4447, 4514, 4520, 4601,
  4608, 4614, 4616, 4678, 4680, 4680, 4682, 4685,
  4688, 4694, 4696, 4696, 4698, 4701, 4704, 4742,
  4744, 4744, 4746, 4749, 4752, 4782, 4784, 4784,
  4786, 4789, 4792, 4798, 4800, 4800, 4802, 4805,
  4808, 4814, 4816, 4822, 4824, 4846, 4848, 4878,
  4880, 4880, 4882, 4885, 4888, 4894, 4896, 4934,
  4936, 4954, 4961, 4988, 5024, 5108, 5121, 5750,
  5761, 5786, 5792, 5872, 5888, 5900, 5902, 5905,
  5920, 5937, 5941, 5942, 5952, 5969, 5984, 5996,
  5998, 6000, 6016, 6070, 6078, 6085, 6087, 6088,
  6100, 6106, 6108, 6108, 6112, 6121, 6160, 6169,
  6176, 6263, 6272, 6312, 7680, 7835, 7840, 7929,
  7936, 7957, 7960, 7965, 7968, 8005, 8008, 8013,
  8016, 8023, 8025, 8025, 8027, 8027, 8029, 8029,
  8031, 8061, 8064, 8116, 8118, 8124, 8126, 8126,
  8130, 8132, 8134, 8140, 8144, 8147, 8150, 8155,
  8160, 8172, 8178, 8180, 8182, 8188, 8206, 8206,
  8305, 8305, 8319, 8319, 8450, 8450, 8455, 8455,
  8458, 8467, 8469, 8469, 8473, 8477, 8484, 8484,
  8486, 8486, 8488, 8488, 8490, 8493, 8495, 8497,
  8499, 8505, 8509, 8511, 8517, 8521, 8544, 8579,
  9014, 9082, 9109, 9109, 9372, 9449, 12293, 12295,
  12321, 12329, 12337, 12341, 12344, 12348, 12353, 12438,
  12445, 12447, 12449, 12538, 12540, 12543, 12549, 12588,
  12593, 12686, 12688, 12727, 12784, 12828, 12832, 12867,
  12896, 12923, 12927, 12976, 12992, 13003, 13008, 13054,
  13056, 13174, 13179, 13277, 13280, 13310, 13312, 19893,
  19968, 42124, 44032, 55203, 57344, 64262, 64275, 64279,
  65313, 65338, 65345, 65370, 65382, 65470, 65474, 65479,
  65482, 65487, 65490, 65495, 65498, 65500, 65536, 173782,
  194560, 195101, 983040, 1048573, 1048576, 1114109, 1470, 1470,
  1472, 1472, 1475, 1475, 1488, 1514, 1520, 1524,
  8207, 8207, 64285, 64285, 64287, 64296, 64298, 64310,
  64312, 64316, 64318, 64318, 64320, 64321, 64323, 64324,
  64326, 64335, 48, 57, 178, 179, 185, 185,
  1776, 1785, 8304, 8304, 8308, 8313, 8320, 8329,
  9312, 9371, 9450, 9450, 65296, 65305, 120782, 120831,
  47, 47, 65295, 65295, 35, 37, 43, 43,
  45, 45, 162, 165, 176, 177, 1642, 1642,
  2546, 2547, 3647, 3647, 6107, 6107, 8240, 8244,
  8314, 8315, 8330, 8331, 8352, 8369, 8494, 8494,
  8722, 8723, 64297, 64297, 65119, 65119, 65122, 65123,
  65129, 65130, 65283, 65285, 65291, 65291, 65293, 65293,
  65504, 65505, 65509, 65510, 1632, 1641, 1643, 1644,
  44, 44, 46, 46, 58, 58, 160, 160,
  1548, 1548, 65104, 65104, 65106, 65106, 65109, 65109,
  65292, 65292, 65294, 65294, 65306, 65306, 10, 10,
  13, 13, 28, 30, 133, 133, 8233, 8233,
  9, 9, 11, 11, 31, 31, 12, 12,
  32, 32, 5760, 5760, 8192, 8202, 8232, 8232,
  8239, 8239, 8287, 8287, 12288, 12288, 0, 8,
  14, 27, 33, 34, 38, 42, 59, 64,
  91, 96, 123, 132, 134, 159, 161, 161,
  166, 169, 171, 175, 180, 180, 182, 184,
  187, 191, 215, 215, 247, 247, 697, 698,
  706, 719, 722, 735, 741, 749, 768, 847,
  864, 879, 884, 885, 894, 894, 900, 901,
  903, 903, 1014, 1014, 1155, 1158, 1160, 1161,
  1418, 1418, 1425, 1441, 1443, 1465, 1467, 1469,
  1471, 1471, 1473, 1474, 1476, 1476, 1611, 1621,
  1648, 1648, 1750, 1756, 1758, 1764, 1767, 1773,
  1807, 1807, 1809, 1809, 1840, 1866, 1958, 1968,
  2305, 2306, 2364, 2364, 2369, 2376, 2381, 2381,
  2385, 2388, 2402, 2403, 2433, 2433, 2492, 2492,
  2497, 2500, 2509, 2509, 2530, 2531, 2562, 2562,
  2620, 2620, 2625, 2626, 2631, 2632, 2635, 2637,
  2672, 2673, 2689, 2690, 2748, 2748, 2753, 2757,
  2759, 2760, 2765, 2765, 2817, 2817, 2876, 2876,
  2879, 2879, 2881, 2883, 2893, 2893, 2902, 2902,
  2946, 2946, 3008, 3008, 3021, 3021, 3134, 3136,
  3142, 3144, 3146, 3149, 3157, 3158, 3263, 3263,
  3270, 3270, 3276, 3277, 3393, 3395, 3405, 3405,
  3530, 3530, 3538, 3540, 3542, 3542, 3633, 3633,
  3636, 3642, 3655, 3662, 3761, 3761, 3764, 3769,
  3771, 3772, 3784, 3789, 3864, 3865, 3893, 3893,
  3895, 3895, 3897, 3901, 3953, 3966, 3968, 3972,
  3974, 3975, 3984, 3991, 3993, 4028, 4038, 4038,
  4141, 4144, 4146, 4146, 4150, 4151, 4153, 4153,
  4184, 4185, 5787, 5788, 5906, 5908, 5938, 5940,
  5970, 5971, 6002, 6003, 6071, 6077, 6086, 6086,
  6089, 6099, 6144, 6158, 6313, 6313, 8125, 8125,
  8127, 8129, 8141, 8143, 8157, 8159, 8173, 8175,
  8189, 8190, 8203, 8205, 8208, 8231, 8234, 8238,
  8245, 8274, 8279, 8279, 8288, 8291, 8298, 8303,
  8316, 8318, 8332, 8334, 8400, 8426, 8448, 8449,
  8451, 8454, 8456, 8457, 8468, 8468, 8470, 8472,
  8478, 8483, 8485, 8485, 8487, 8487, 8489, 8489,
  8498, 8498, 8506, 8506, 8512, 8516, 8522, 8523,
  8531, 8543, 8592, 8721, 8724, 9013, 9083, 9108,
  9110, 9166, 9216, 9254, 9280, 9290, 9451, 9470,
  9472, 9747, 9750, 9751, 9753, 9853, 9856, 9865,
  9985, 9988, 9990, 9993, 9996, 10023, 10025, 10059,
  10061, 10061, 10063, 10066, 10070, 10070, 10072, 10078,
  10081, 10132, 10136, 10159, 10161, 10174, 10192, 10219,
  10224, 11007, 11904, 11929, 11931, 12019, 12032, 12245,
  12272, 12283, 12289, 12292, 12296, 12320, 12330, 12336,
  12342, 12343, 12349, 12351, 12441, 12444, 12448, 12448,
  12539, 12539, 12881, 12895, 12977, 12991, 42128, 42182,
  64286, 64286, 64830, 64831, 65024, 65039, 65056, 65059,
  65072, 65094, 65097, 65103, 65105, 65105, 65108, 65108,
  65110, 65118, 65120, 65121, 65124, 65126, 65128, 65128,
  65131, 65131, 65279, 65279, 65281, 65282, 65286, 65290,
  65307, 65312, 65339, 65344, 65371, 65381, 65506, 65508,
  65512, 65518, 65529, 65533, 119143, 119145, 119155, 119170,
  119173, 119179, 119210, 119213, 917505, 917505, 917536, 917631,
  192, 197, 199, 207, 209, 214, 217, 221,
  224, 229, 231, 239, 241, 246, 249, 253,
  255, 271, 274, 293, 296, 304, 308, 311,
  313, 318, 323, 328, 332, 337, 340, 357,
  360, 382, 416, 417, 431, 432, 461, 476,
  478, 483, 486, 496, 500, 501, 504, 539,
  542, 543, 550, 563, 832, 833, 835, 836,
  884, 884, 894, 894, 901, 906, 908, 908,
  910, 912, 938, 944, 970, 974, 979, 980,
  1024, 1025, 1027, 1027, 1031, 1031, 1036, 1038,
  1049, 1049, 1081, 1081, 1104, 1105, 1107, 1107,
  1111, 1111, 1116, 1118, 1142, 1143, 1217, 1218,
  1232, 1235, 1238, 1239, 1242, 1247, 1250, 1255,
  1258, 1269, 1272, 1273, 1570, 1574, 1728, 1728,
  1730, 1730, 1747, 1747, 2345, 2345, 2353, 2353,
  2356, 2356, 2392, 2399, 2507, 2508, 2524, 2525,
  2527, 2527, 2611, 2611, 2614, 2614, 2649, 2651,
  2654, 2654, 2888, 2888, 2891, 2892, 2908, 2909,
  2964, 2964, 3018, 3020, 3144, 3144, 3264, 3264,
  3271, 3272, 3274, 3275, 3402, 3404, 3546, 3546,
  3548, 3550, 3907, 3907, 3917, 3917, 3922, 3922,
  3927, 3927, 3932, 3932, 3945, 3945, 3955, 3955,
  3957, 3958, 3960, 3960, 3969, 3969, 3987, 3987,
  3997, 3997, 4002, 4002, 4007, 4007, 4012, 4012,
  4025, 4025, 4134, 4134, 7680, 7833, 7835, 7835,
  7840, 7929, 7936, 7957, 7960, 7965, 7968, 8005,
  8008, 8013, 8016, 8023, 8025, 8025, 8027, 8027,
  8029, 8029, 8031, 8061, 8064, 8116, 8118, 8124,
  8126, 8126, 8129, 8132, 8134, 8147, 8150, 8155,
  8157, 8175, 8178, 8180, 8182, 8189, 8192, 8193,
  8486, 8486, 8490, 8491, 8602, 8603, 8622, 8622,
  8653, 8655, 8708, 8708, 8713, 8713, 8716, 8716,
  8740, 8740, 8742, 8742, 8769, 8769, 8772, 8772,
  8775, 8775, 8777, 8777, 8800, 8800, 8802, 8802,
  8813, 8817, 8820, 8821, 8824, 8825, 8832, 8833,
  8836, 8837, 8840, 8841, 8876, 8879, 8928, 8931,
  8938, 8941, 9001, 9002, 10972, 10972, 12364, 12364,
  12366, 12366, 12368, 12368, 12370, 12370, 12372, 12372,
  12374, 12374, 12376, 12376, 12378, 12378, 12380, 12380,
  12382, 12382, 12384, 12384, 12386, 12386, 12389, 12389,
  12391, 12391, 12393, 12393, 12400, 12401, 12403, 12404,
  12406, 12407, 12409, 12410, 12412, 12413, 12436, 12436,
  12446, 12446, 12460, 12460, 12462, 12462, 12464, 12464,
  12466, 12466, 12468, 12468, 12470, 12470, 12472, 12472,
  12474, 12474, 12476, 12476, 12478, 12478, 12480, 12480,
  12482, 12482, 12485, 12485, 12487, 12487, 12489, 12489,
  12496, 12497, 12499, 12500, 12502, 12503, 12505, 12506,
  12508, 12509, 12532, 12532, 12535, 12538, 12542, 12542,
  63746, 64013, 64016, 64016, 64018, 64018, 64021, 64030,
  64032, 64032, 64034, 64034, 64037, 64038, 64042, 64045,
  64048, 64106, 64285, 64285, 64287, 64287, 64298, 64310,
  64312, 64316, 64318, 64318, 64320, 64321, 64323, 64324,
  64326, 64334, 119134, 119140, 119227, 119232, 194560, 195101,
  0, 544, 546, 563, 592, 685, 688, 750,
  768, 847, 864, 879, 884, 885, 890, 890,
  894, 894, 900, 906, 908, 908, 910, 929,
  931, 974, 976, 1014, 1024, 1158, 1160, 1230,
  1232, 1269, 1272, 1273, 1280, 1295, 1329, 1366,
  1369, 1375, 1377, 1415, 1417, 1418, 1425, 1441,
  1443, 1465, 1467, 1476, 1488, 1514, 1520, 1524,
  1548, 1548, 1563, 1563, 1567, 1567, 1569, 1594,
  1600, 1621, 1632, 1773, 1776, 1790, 1792, 1805,
  1807, 1836, 1840, 1866, 1920, 1969, 2305, 2307,
  2309, 2361, 2364, 2381, 2384, 2388, 2392, 2416,
  2433, 2435, 2437, 2444, 2447, 2448, 2451, 2472,
  2474, 2480, 2482, 2482, 2486, 2489, 2492, 2492,
  2494, 2500, 2503, 2504, 2507, 2509, 2519, 2519,
  2524, 2525, 2527, 2531, 2534, 2554, 2562, 2562,
  2565, 2570, 2575, 2576, 2579, 2600, 2602, 2608,
  2610, 2611, 2613, 2614, 2616, 2617, 2620, 2620,
  2622, 2626, 2631, 2632, 2635, 2637, 2649, 2652,
  2654, 2654, 2662, 2676, 2689, 2691, 2693, 2699,
  2701, 2701, 2703, 2705, 2707, 2728, 2730, 2736,
  2738, 2739, 2741, 2745, 2748, 2757, 2759, 2761,
  2763, 2765, 2768, 2768, 2784, 2784, 2790, 2799,
  2817, 2819, 2821, 2828, 2831, 2832, 2835, 2856,
  2858, 2864, 2866, 2867, 2870, 2873, 2876, 2883,
  2887, 2888, 2891, 2893, 2902, 2903, 2908, 2909,
  2911, 2913, 2918, 2928, 2946, 2947, 2949, 2954,
  2958, 2960, 2962, 2965, 2969, 2970, 2972, 2972,
  2974, 2975, 2979, 2980, 2984, 2986, 2990, 2997,
  2999, 3001, 3006, 3010, 3014, 3016, 3018, 3021,
  3031, 3031, 3047, 3058, 3073, 3075, 3077, 3084,
  3086, 3088, 3090, 3112, 3114, 3123, 3125, 3129,
  3134, 3140, 3142, 3144, 3146, 3149, 3157, 3158,
  3168, 3169, 3174, 3183, 3202, 3203, 3205, 3212,
  3214, 3216, 3218, 3240, 3242, 3251, 3253, 3257,
  3262, 3268, 3270, 3272, 3274, 3277, 3285, 3286,
  3294, 3294, 3296, 3297, 3302, 3311, 3330, 3331,
  3333, 3340, 3342, 3344, 3346, 3368, 3370, 3385,
  3390, 3395, 3398, 3400, 3402, 3405, 3415, 3415,
  3424, 3425, 3430, 3439, 3458, 3459, 3461, 3478,
  3482, 3505, 3507, 3515, 3517, 3517, 3520, 3526,
  3530, 3530, 3535, 3540, 3542, 3542, 3544, 3551,
  3570, 3572, 3585, 3642, 3647, 3675, 3713, 3714,
  3716, 3716, 3719, 3720, 3722, 3722, 3725, 3725,
  3732, 3735, 3737, 3743, 3745, 3747, 3749, 3749,
  3751, 3751, 3754, 3755, 3757, 3769, 3771, 3773,
  3776, 3780, 3782, 3782, 3784, 3789, 3792, 3801,
  3804, 3805, 3840, 3911, 3913, 3946, 3953, 3979,
  3984, 3991, 3993, 4028, 4030, 4044, 4047, 4047,
  4096, 4129, 4131, 4135, 4137, 4138, 4140, 4146,
  4150, 4153, 4160, 4185, 4256, 4293, 4304, 4344,
  4347, 4347, 4352, 4441, 4447, 4514, 4520, 4601,
  4608, 4614, 4616, 4678, 4680, 4680, 4682, 4685,
  4688, 4694, 4696, 4696, 4698, 4701, 4704, 4742,
  4744, 4744, 4746, 4749, 4752, 4782, 4784, 4784,
  4786, 4789, 4792, 4798, 4800, 4800, 4802, 4805,
  4808, 4814, 4816, 4822, 4824, 4846, 4848, 4878,
  4880, 4880, 4882, 4885, 4888, 4894, 4896, 4934,
  4936, 4954, 4961, 4988, 5024, 5108, 5121, 5750,
  5760, 5788, 5792, 5872, 5888, 5900, 5902, 5908,
  5920, 5942, 5952, 5971, 5984, 5996, 5998, 6000,
  6002, 6003, 6016, 6108, 6112, 6121, 6144, 6158,
  6160, 6169, 6176, 6263, 6272, 6313, 7680, 7835,
  7840, 7929, 7936, 7957, 7960, 7965, 7968, 8005,
  8008, 8013, 8016, 8023, 8025, 8025, 8027, 8027,
  8029, 8029, 8031, 8061, 8064, 8116, 8118, 8132,
  8134, 8147, 8150, 8155, 8157, 8175, 8178, 8180,
  8182, 8190, 8192, 8274, 8279, 8279, 8287, 8291,
  8298, 8305, 8308, 8334, 8352, 8369, 8400, 8426,
  8448, 8506, 8509, 8523, 8531, 8579, 8592, 9166,
  9216, 9254, 9280, 9290, 9312, 9470, 9472, 9747,
  9750, 9751, 9753, 9853, 9856, 9865, 9985, 9988,
  9990, 9993, 9996, 10023, 10025, 10059, 10061, 10061,
  10063, 10066, 10070, 10070, 10072, 10078, 10081, 10132,
  10136, 10159, 10161, 10174, 10192, 10219, 10224, 11007,
  11904, 11929, 11931, 12019, 12032, 12245, 12272, 12283,
  12288, 12351, 12353, 12438, 12441, 12543, 12549, 12588,
  12593, 12686, 12688, 12727, 12784, 12828, 12832, 12867,
  12881, 12923, 12927, 13003, 13008, 13054, 13056, 13174,
  13179, 13277, 13280, 13310, 13312, 19893, 19968, 40869,
  40960, 42124, 42128, 42182, 44032, 55203, 63744, 64262,
  64275, 64279, 64285, 64310, 64312, 64316, 64318, 64318,
  64320, 64321, 64323, 64324, 64326, 64433, 64467, 64831,
  64848, 64911, 64914, 64967, 65008, 65020, 65024, 65039,
  65056, 65059, 65072, 65094, 65097, 65106, 65108, 65126,
  65128, 65131, 65136, 65140, 65142, 65276, 65279, 65279,
  65281, 65470, 65474, 65479, 65482, 65487, 65490, 65495,
  65498, 65500, 65504, 65510, 65512, 65518, 65529, 65533,
  66304, 66334, 66336, 66339, 66352, 66378, 66560, 66597,
  66600, 66637, 118784, 119029, 119040, 119078, 119082, 119261,
  119808, 119892, 119894, 119964, 119966, 119967, 119970, 119970,
  119973, 119974, 119977, 119980, 119982, 119993, 119995, 119995,
  119997, 120000, 120002, 120003, 120005, 120069, 120071, 120074,
  120077, 120084, 120086, 120092, 120094, 120121, 120123, 120126,
  120128, 120132, 120134, 120134, 120138, 120144, 120146, 120483,
  120488, 120777, 120782, 120831, 131072, 173782, 194560, 195101,
  917505, 917505, 917536, 917631, 171, 171, 8216, 8216,
  8219, 8220, 8223, 8223, 8249, 8249, 187, 187,
  8217, 8217, 8221, 8221, 8250, 8250, 1563, 1563,
  1567, 1567, 1569, 1594, 1600, 1610, 1645, 1647,
  1649, 1749, 1757, 1757, 1765, 1766, 1786, 1790,
  1792, 1805, 1808, 1808, 1810, 1836, 1920, 1957,
  1969, 1969, 64336, 64433, 64467, 64829, 64848, 64911,
  64914, 64967, 65008, 65020, 65136, 65140, 65142, 65276
};

c_global static const krb5_ui_4 _uccase_size = 1504;

c_global static const krb5_ui_2 _uccase_len[2] = { 745, 755 };

c_global static const krb5_ui_4 _uccase_map[4512] = {
  65, 97, 65, 66, 98, 66, 67, 99,
  67, 68, 100, 68, 69, 101, 69, 70,
  102, 70, 71, 103, 71, 72, 104, 72,
  73, 105, 73, 74, 106, 74, 75, 107,
  75, 76, 108, 76, 77, 109, 77, 78,
  110, 78, 79, 111, 79, 80, 112, 80,
  81, 113, 81, 82, 114, 82, 83, 115,
  83, 84, 116, 84, 85, 117, 85, 86,
  118, 86, 87, 119, 87, 88, 120, 88,
  89, 121, 89, 90, 122, 90, 192, 224,
  192, 193, 225, 193, 194, 226, 194, 195,
  227, 195, 196, 228, 196, 197, 229, 197,
  198, 230, 198, 199, 231, 199, 200, 232,
  200, 201, 233, 201, 202, 234, 202, 203,
  235, 203, 204, 236, 204, 205, 237, 205,
  206, 238, 206, 207, 239, 207, 208, 240,
  208, 209, 241, 209, 210, 242, 210, 211,
  243, 211, 212, 244, 212, 213, 245, 213,
  214, 246, 214, 216, 248, 216, 217, 249,
  217, 218, 250, 218, 219, 251, 219, 220,
  252, 220, 221, 253, 221, 222, 254, 222,
  256, 257, 256, 258, 259, 258, 260, 261,
  260, 262, 263, 262, 264, 265, 264, 266,
  267, 266, 268, 269, 268, 270, 271, 270,
  272, 273, 272, 274, 275, 274, 276, 277,
  276, 278, 279, 278, 280, 281, 280, 282,
  283, 282, 284, 285, 284, 286, 287, 286,
  288, 289, 288, 290, 291, 290, 292, 293,
  292, 294, 295, 294, 296, 297, 296, 298,
  299, 298, 300, 301, 300, 302, 303, 302,
  304, 105, 304, 306, 307, 306, 308, 309,
  308, 310, 311, 310, 313, 314, 313, 315,
  316, 315, 317, 318, 317, 319, 320, 319,
  321, 322, 321, 323, 324, 323, 325, 326,
  325, 327, 328, 327, 330, 331, 330, 332,
  333, 332, 334, 335, 334, 336, 337, 336,
  338, 339, 338, 340, 341, 340, 342, 343,
  342, 344, 345, 344, 346, 347, 346, 348,
  349, 348, 350, 351, 350, 352, 353, 352,
  354, 355, 354, 356, 357, 356, 358, 359,
  358, 360, 361, 360, 362, 363, 362, 364,
  365, 364, 366, 367, 366, 368, 369, 368,
  370, 371, 370, 372, 373, 372, 374, 375,
  374, 376, 255, 376, 377, 378, 377, 379,
  380, 379, 381, 382, 381, 385, 595, 385,
  386, 387, 386, 388, 389, 388, 390, 596,
  390, 391, 392, 391, 393, 598, 393, 394,
  599, 394, 395, 396, 395, 398, 477, 398,
  399, 601, 399, 400, 603, 400, 401, 402,
  401, 403, 608, 403, 404, 611, 404, 406,
  617, 406, 407, 616, 407, 408, 409, 408,
  412, 623, 412, 413, 626, 413, 415, 629,
  415, 416, 417, 416, 418, 419, 418, 420,
  421, 420, 422, 640, 422, 423, 424, 423,
  425, 643, 425, 428, 429, 428, 430, 648,
  430, 431, 432, 431, 433, 650, 433, 434,
  651, 434, 435, 436, 435, 437, 438, 437,
  439, 658, 439, 440, 441, 440, 444, 445,
  444, 452, 454, 453, 455, 457, 456, 458,
  460, 459, 461, 462, 461, 463, 464, 463,
  465, 466, 465, 467, 468, 467, 469, 470,
  469, 471, 472, 471, 473, 474, 473, 475,
  476, 475, 478, 479, 478, 480, 481, 480,
  482, 483, 482, 484, 485, 484, 486, 487,
  486, 488, 489, 488, 490, 491, 490, 492,
  493, 492, 494, 495, 494, 497, 499, 498,
  500, 501, 500, 502, 405, 502, 503, 447,
  503, 504, 505, 504, 506, 507, 506, 508,
  509, 508, 510, 511, 510, 512, 513, 512,
  514, 515, 514, 516, 517, 516, 518, 519,
  518, 520, 521, 520, 522, 523, 522, 524,
  525, 524, 526, 527, 526, 528, 529, 528,
  530, 531, 530, 532, 533, 532, 534, 535,
  534, 536, 537, 536, 538, 539, 538, 540,
  541, 540, 542, 543, 542, 544, 414, 544,
  546, 547, 546, 548, 549, 548, 550, 551,
  550, 552, 553, 552, 554, 555, 554, 556,
  557, 556, 558, 559, 558, 560, 561, 560,
  562, 563, 562, 902, 940, 902, 904, 941,
  904, 905, 942, 905, 906, 943, 906, 908,
  972, 908, 910, 973, 910, 911, 974, 911,
  913, 945, 913, 914, 946, 914, 915, 947,
  915, 916, 948, 916, 917, 949, 917, 918,
  950, 918, 919, 951, 919, 920, 952, 920,
  921, 953, 921, 922, 954, 922, 923, 955,
  923, 924, 956, 924, 925, 957, 925, 926,
  958, 926, 927, 959, 927, 928, 960, 928,
  929, 961, 929, 931, 963, 931, 932, 964,
  932, 933, 965, 933, 934, 966, 934, 935,
  967, 935, 936, 968, 936, 937, 969, 937,
  938, 970, 938, 939, 971, 939, 984, 985,
  984, 986, 987, 986, 988, 989, 988, 990,
  991, 990, 992, 993, 992, 994, 995, 994,
  996, 997, 996, 998, 999, 998, 1000, 1001,
  1000, 1002, 1003, 1002, 1004, 1005, 1004, 1006,
  1007, 1006, 1012, 952, 1012, 1024, 1104, 1024,
  1025, 1105, 1025, 1026, 1106, 1026, 1027, 1107,
  1027, 1028, 1108, 1028, 1029, 1109, 1029, 1030,
  1110, 1030, 1031, 1111, 1031, 1032, 1112, 1032,
  1033, 1113, 1033, 1034, 1114, 1034, 1035, 1115,
  1035, 1036, 1116, 1036, 1037, 1117, 1037, 1038,
  1118, 1038, 1039, 1119, 1039, 1040, 1072, 1040,
  1041, 1073, 1041, 1042, 1074, 1042, 1043, 1075,
  1043, 1044, 1076, 1044, 1045, 1077, 1045, 1046,
  1078, 1046, 1047, 1079, 1047, 1048, 1080, 1048,
  1049, 1081, 1049, 1050, 1082, 1050, 1051, 1083,
  1051, 1052, 1084, 1052, 1053, 1085, 1053, 1054,
  1086, 1054, 1055, 1087, 1055, 1056, 1088, 1056,
  1057, 1089, 1057, 1058, 1090, 1058, 1059, 1091,
  1059, 1060, 1092, 1060, 1061, 1093, 1061, 1062,
  1094, 1062, 1063, 1095, 1063, 1064, 1096, 1064,
  1065, 1097, 1065, 1066, 1098, 1066, 1067, 1099,
  1067, 1068, 1100, 1068, 1069, 1101, 1069, 1070,
  1102, 1070, 1071, 1103, 1071, 1120, 1121, 1120,
  1122, 1123, 1122, 1124, 1125, 1124, 1126, 1127,
  1126, 1128, 1129, 1128, 1130, 1131, 1130, 1132,
  1133, 1132, 1134, 1135, 1134, 1136, 1137, 1136,
  1138, 1139, 1138, 1140, 1141, 1140, 1142, 1143,
  1142, 1144, 1145, 1144, 1146, 1147, 1146, 1148,
  1149, 1148, 1150, 1151, 1150, 1152, 1153, 1152,
  1162, 1163, 1162, 1164, 1165, 1164, 1166, 1167,
  1166, 1168, 1169, 1168, 1170, 1171, 1170, 1172,
  1173, 1172, 1174, 1175, 1174, 1176, 1177, 1176,
  1178, 1179, 1178, 1180, 1181, 1180, 1182, 1183,
  1182, 1184, 1185, 1184, 1186, 1187, 1186, 1188,
  1189, 1188, 1190, 1191, 1190, 1192, 1193, 1192,
  1194, 1195, 1194, 1196, 1197, 1196, 1198, 1199,
  1198, 1200, 1201, 1200, 1202, 1203, 1202, 1204,
  1205, 1204, 1206, 1207, 1206, 1208, 1209, 1208,
  1210, 1211, 1210, 1212, 1213, 1212, 1214, 1215,
  1214, 1217, 1218, 1217, 1219, 1220, 1219, 1221,
  1222, 1221, 1223, 1224, 1223, 1225, 1226, 1225,
  1227, 1228, 1227, 1229, 1230, 1229, 1232, 1233,
  1232, 1234, 1235, 1234, 1236, 1237, 1236, 1238,
  1239, 1238, 1240, 1241, 1240, 1242, 1243, 1242,
  1244, 1245, 1244, 1246, 1247, 1246, 1248, 1249,
  1248, 1250, 1251, 1250, 1252, 1253, 1252, 1254,
  1255, 1254, 1256, 1257, 1256, 1258, 1259, 1258,
  1260, 1261, 1260, 1262, 1263, 1262, 1264, 1265,
  1264, 1266, 1267, 1266, 1268, 1269, 1268, 1272,
  1273, 1272, 1280, 1281, 1280, 1282, 1283, 1282,
  1284, 1285, 1284, 1286, 1287, 1286, 1288, 1289,
  1288, 1290, 1291, 1290, 1292, 1293, 1292, 1294,
  1295, 1294, 1329, 1377, 1329, 1330, 1378, 1330,
  1331, 1379, 1331, 1332, 1380, 1332, 1333, 1381,
  1333, 1334, 1382, 1334, 1335, 1383, 1335, 1336,
  1384, 1336, 1337, 1385, 1337, 1338, 1386, 1338,
  1339, 1387, 1339, 1340, 1388, 1340, 1341, 1389,
  1341, 1342, 1390, 1342, 1343, 1391, 1343, 1344,
  1392, 1344, 1345, 1393, 1345, 1346, 1394, 1346,
  1347, 1395, 1347, 1348, 1396, 1348, 1349, 1397,
  1349, 1350, 1398, 1350, 1351, 1399, 1351, 1352,
  1400, 1352, 1353, 1401, 1353, 1354, 1402, 1354,
  1355, 1403, 1355, 1356, 1404, 1356, 1357, 1405,
  1357, 1358, 1406, 1358, 1359, 1407, 1359, 1360,
  1408, 1360, 1361, 1409, 1361, 1362, 1410, 1362,
  1363, 1411, 1363, 1364, 1412, 1364, 1365, 1413,
  1365, 1366, 1414, 1366, 7680, 7681, 7680, 7682,
  7683, 7682, 7684, 7685, 7684, 7686, 7687, 7686,
  7688, 7689, 7688, 7690, 7691, 7690, 7692, 7693,
  7692, 7694, 7695, 7694, 7696, 7697, 7696, 7698,
  7699, 7698, 7700, 7701, 7700, 7702, 7703, 7702,
  7704, 7705, 7704, 7706, 7707, 7706, 7708, 7709,
  7708, 7710, 7711, 7710, 7712, 7713, 7712, 7714,
  7715, 7714, 7716, 7717, 7716, 7718, 7719, 7718,
  7720, 7721, 7720, 7722, 7723, 7722, 7724, 7725,
  7724, 7726, 7727, 7726, 7728, 7729, 7728, 7730,
  7731, 7730, 7732, 7733, 7732, 7734, 7735, 7734,
  7736, 7737, 7736, 7738, 7739, 7738, 7740, 7741,
  7740, 7742, 7743, 7742, 7744, 7745, 7744, 7746,
  7747, 7746, 7748, 7749, 7748, 7750, 7751, 7750,
  7752, 7753, 7752, 7754, 7755, 7754, 7756, 7757,
  7756, 7758, 7759, 7758, 7760, 7761, 7760, 7762,
  7763, 7762, 7764, 7765, 7764, 7766, 7767, 7766,
  7768, 7769, 7768, 7770, 7771, 7770, 7772, 7773,
  7772, 7774, 7775, 7774, 7776, 7777, 7776, 7778,
  7779, 7778, 7780, 7781, 7780, 7782, 7783, 7782,
  7784, 7785, 7784, 7786, 7787, 7786, 7788, 7789,
  7788, 7790, 7791, 7790, 7792, 7793, 7792, 7794,
  7795, 7794, 7796, 7797, 7796, 7798, 7799, 7798,
  7800, 7801, 7800, 7802, 7803, 7802, 7804, 7805,
  7804, 7806, 7807, 7806, 7808, 7809, 7808, 7810,
  7811, 7810, 7812, 7813, 7812, 7814, 7815, 7814,
  7816, 7817, 7816, 7818, 7819, 7818, 7820, 7821,
  7820, 7822, 7823, 7822, 7824, 7825, 7824, 7826,
  7827, 7826, 7828, 7829, 7828, 7840, 7841, 7840,
  7842, 7843, 7842, 7844, 7845, 7844, 7846, 7847,
  7846, 7848, 7849, 7848, 7850, 7851, 7850, 7852,
  7853, 7852, 7854, 7855, 7854, 7856, 7857, 7856,
  7858, 7859, 7858, 7860, 7861, 7860, 7862, 7863,
  7862, 7864, 7865, 7864, 7866, 7867, 7866, 7868,
  7869, 7868, 7870, 7871, 7870, 7872, 7873, 7872,
  7874, 7875, 7874, 7876, 7877, 7876, 7878, 7879,
  7878, 7880, 7881, 7880, 7882, 7883, 7882, 7884,
  7885, 7884, 7886, 7887, 7886, 7888, 7889, 7888,
  7890, 7891, 7890, 7892, 7893, 7892, 7894, 7895,
  7894, 7896, 7897, 7896, 7898, 7899, 7898, 7900,
  7901, 7900, 7902, 7903, 7902, 7904, 7905, 7904,
  7906, 7907, 7906, 7908, 7909, 7908, 7910, 7911,
  7910, 7912, 7913, 7912, 7914, 7915, 7914, 7916,
  7917, 7916, 7918, 7919, 7918, 7920, 7921, 7920,
  7922, 7923, 7922, 7924, 7925, 7924, 7926, 7927,
  7926, 7928, 7929, 7928, 7944, 7936, 7944, 7945,
  7937, 7945, 7946, 7938, 7946, 7947, 7939, 7947,
  7948, 7940, 7948, 7949, 7941, 7949, 7950, 7942,
  7950, 7951, 7943, 7951, 7960, 7952, 7960, 7961,
  7953, 7961, 7962, 7954, 7962, 7963, 7955, 7963,
  7964, 7956, 7964, 7965, 7957, 7965, 7976, 7968,
  7976, 7977, 7969, 7977, 7978, 7970, 7978, 7979,
  7971, 7979, 7980, 7972, 7980, 7981, 7973, 7981,
  7982, 7974, 7982, 7983, 7975, 7983, 7992, 7984,
  7992, 7993, 7985, 7993, 7994, 7986, 7994, 7995,
  7987, 7995, 7996, 7988, 7996, 7997, 7989, 7997,
  7998, 7990, 7998, 7999, 7991, 7999, 8008, 8000,
  8008, 8009, 8001, 8009, 8010, 8002, 8010, 8011,
  8003, 8011, 8012, 8004, 8012, 8013, 8005, 8013,
  8025, 8017, 8025, 8027, 8019, 8027, 8029, 8021,
  8029, 8031, 8023, 8031, 8040, 8032, 8040, 8041,
  8033, 8041, 8042, 8034, 8042, 8043, 8035, 8043,
  8044, 8036, 8044, 8045, 8037, 8045, 8046, 8038,
  8046, 8047, 8039, 8047, 8072, 8064, 8072, 8073,
  8065, 8073, 8074, 8066, 8074, 8075, 8067, 8075,
  8076, 8068, 8076, 8077, 8069, 8077, 8078, 8070,
  8078, 8079, 8071, 8079, 8088, 8080, 8088, 8089,
  8081, 8089, 8090, 8082, 8090, 8091, 8083, 8091,
  8092, 8084, 8092, 8093, 8085, 8093, 8094, 8086,
  8094, 8095, 8087, 8095, 8104, 8096, 8104, 8105,
  8097, 8105, 8106, 8098, 8106, 8107, 8099, 8107,
  8108, 8100, 8108, 8109, 8101, 8109, 8110, 8102,
  8110, 8111, 8103, 8111, 8120, 8112, 8120, 8121,
  8113, 8121, 8122, 8048, 8122, 8123, 8049, 8123,
  8124, 8115, 8124, 8136, 8050, 8136, 8137, 8051,
  8137, 8138, 8052, 8138, 8139, 8053, 8139, 8140,
  8131, 8140, 8152, 8144, 8152, 8153, 8145, 8153,
  8154, 8054, 8154, 8155, 8055, 8155, 8168, 8160,
  8168, 8169, 8161, 8169, 8170, 8058, 8170, 8171,
  8059, 8171, 8172, 8165, 8172, 8184, 8056, 8184,
  8185, 8057, 8185, 8186, 8060, 8186, 8187, 8061,
  8187, 8188, 8179, 8188, 8486, 969, 8486, 8490,
  107, 8490, 8491, 229, 8491, 8544, 8560, 8544,
  8545, 8561, 8545, 8546, 8562, 8546, 8547, 8563,
  8547, 8548, 8564, 8548, 8549, 8565, 8549, 8550,
  8566, 8550, 8551, 8567, 8551, 8552, 8568, 8552,
  8553, 8569, 8553, 8554, 8570, 8554, 8555, 8571,
  8555, 8556, 8572, 8556, 8557, 8573, 8557, 8558,
  8574, 8558, 8559, 8575, 8559, 9398, 9424, 9398,
  9399, 9425, 9399, 9400, 9426, 9400, 9401, 9427,
  9401, 9402, 9428, 9402, 9403, 9429, 9403, 9404,
  9430, 9404, 9405, 9431, 9405, 9406, 9432, 9406,
  9407, 9433, 9407, 9408, 9434, 9408, 9409, 9435,
  9409, 9410, 9436, 9410, 9411, 9437, 9411, 9412,
  9438, 9412, 9413, 9439, 9413, 9414, 9440, 9414,
  9415, 9441, 9415, 9416, 9442, 9416, 9417, 9443,
  9417, 9418, 9444, 9418, 9419, 9445, 9419, 9420,
  9446, 9420, 9421, 9447, 9421, 9422, 9448, 9422,
  9423, 9449, 9423, 65313, 65345, 65313, 65314, 65346,
  65314, 65315, 65347, 65315, 65316, 65348, 65316, 65317,
  65349, 65317, 65318, 65350, 65318, 65319, 65351, 65319,
  65320, 65352, 65320, 65321, 65353, 65321, 65322, 65354,
  65322, 65323, 65355, 65323, 65324, 65356, 65324, 65325,
  65357, 65325, 65326, 65358, 65326, 65327, 65359, 65327,
  65328, 65360, 65328, 65329, 65361, 65329, 65330, 65362,
  65330, 65331, 65363, 65331, 65332, 65364, 65332, 65333,
  65365, 65333, 65334, 65366, 65334, 65335, 65367, 65335,
  65336, 65368, 65336, 65337, 65369, 65337, 65338, 65370,
  65338, 66560, 66600, 66560, 66561, 66601, 66561, 66562,
  66602, 66562, 66563, 66603, 66563, 66564, 66604, 66564,
  66565, 66605, 66565, 66566, 66606, 66566, 66567, 66607,
  66567, 66568, 66608, 66568, 66569, 66609, 66569, 66570,
  66610, 66570, 66571, 66611, 66571, 66572, 66612, 66572,
  66573, 66613, 66573, 66574, 66614, 66574, 66575, 66615,
  66575, 66576, 66616, 66576, 66577, 66617, 66577, 66578,
  66618, 66578, 66579, 66619, 66579, 66580, 66620, 66580,
  66581, 66621, 66581, 66582, 66622, 66582, 66583, 66623,
  66583, 66584, 66624, 66584, 66585, 66625, 66585, 66586,
  66626, 66586, 66587, 66627, 66587, 66588, 66628, 66588,
  66589, 66629, 66589, 66590, 66630, 66590, 66591, 66631,
  66591, 66592, 66632, 66592, 66593, 66633, 66593, 66594,
  66634, 66594, 66595, 66635, 66595, 66596, 66636, 66596,
  66597, 66637, 66597, 97, 65, 65, 98, 66,
  66, 99, 67, 67, 100, 68, 68, 101,
  69, 69, 102, 70, 70, 103, 71, 71,
  104, 72, 72, 105, 73, 73, 106, 74,
  74, 107, 75, 75, 108, 76, 76, 109,
  77, 77, 110, 78, 78, 111, 79, 79,
  112, 80, 80, 113, 81, 81, 114, 82,
  82, 115, 83, 83, 116, 84, 84, 117,
  85, 85, 118, 86, 86, 119, 87, 87,
  120, 88, 88, 121, 89, 89, 122, 90,
  90, 181, 924, 924, 224, 192, 192, 225,
  193, 193, 226, 194, 194, 227, 195, 195,
  228, 196, 196, 229, 197, 197, 230, 198,
  198, 231, 199, 199, 232, 200, 200, 233,
  201, 201, 234, 202, 202, 235, 203, 203,
  236, 204, 204, 237, 205, 205, 238, 206,
  206, 239, 207, 207, 240, 208, 208, 241,
  209, 209, 242, 210, 210, 243, 211, 211,
  244, 212, 212, 245, 213, 213, 246, 214,
  214, 248, 216, 216, 249, 217, 217, 250,
  218, 218, 251, 219, 219, 252, 220, 220,
  253, 221, 221, 254, 222, 222, 255, 376,
  376, 257, 256, 256, 259, 258, 258, 261,
  260, 260, 263, 262, 262, 265, 264, 264,
  267, 266, 266, 269, 268, 268, 271, 270,
  270, 273, 272, 272, 275, 274, 274, 277,
  276, 276, 279, 278, 278, 281, 280, 280,
  283, 282, 282, 285, 284, 284, 287, 286,
  286, 289, 288, 288, 291, 290, 290, 293,
  292, 292, 295, 294, 294, 297, 296, 296,
  299, 298, 298, 301, 300, 300, 303, 302,
  302, 305, 73, 73, 307, 306, 306, 309,
  308, 308, 311, 310, 310, 314, 313, 313,
  316, 315, 315, 318, 317, 317, 320, 319,
  319, 322, 321, 321, 324, 323, 323, 326,
  325, 325, 328, 327, 327, 331, 330, 330,
  333, 332, 332, 335, 334, 334, 337, 336,
  336, 339, 338, 338, 341, 340, 340, 343,
  342, 342, 345, 344, 344, 347, 346, 346,
  349, 348, 348, 351, 350, 350, 353, 352,
  352, 355, 354, 354, 357, 356, 356, 359,
  358, 358, 361, 360, 360, 363, 362, 362,
  365, 364, 364, 367, 366, 366, 369, 368,
  368, 371, 370, 370, 373, 372, 372, 375,
  374, 374, 378, 377, 377, 380, 379, 379,
  382, 381, 381, 383, 83, 83, 387, 386,
  386, 389, 388, 388, 392, 391, 391, 396,
  395, 395, 402, 401, 401, 405, 502, 502,
  409, 408, 408, 414, 544, 544, 417, 416,
  416, 419, 418, 418, 421, 420, 420, 424,
  423, 423, 429, 428, 428, 432, 431, 431,
  436, 435, 435, 438, 437, 437, 441, 440,
  440, 445, 444, 444, 447, 503, 503, 454,
  452, 453, 457, 455, 456, 460, 458, 459,
  462, 461, 461, 464, 463, 463, 466, 465,
  465, 468, 467, 467, 470, 469, 469, 472,
  471, 471, 474, 473, 473, 476, 475, 475,
  477, 398, 398, 479, 478, 478, 481, 480,
  480, 483, 482, 482, 485, 484, 484, 487,
  486, 486, 489, 488, 488, 491, 490, 490,
  493, 492, 492, 495, 494, 494, 499, 497,
  498, 501, 500, 500, 505, 504, 504, 507,
  506, 506, 509, 508, 508, 511, 510, 510,
  513, 512, 512, 515, 514, 514, 517, 516,
  516, 519, 518, 518, 521, 520, 520, 523,
  522, 522, 525, 524, 524, 527, 526, 526,
  529, 528, 528, 531, 530, 530, 533, 532,
  532, 535, 534, 534, 537, 536, 536, 539,
  538, 538, 541, 540, 540, 543, 542, 542,
  547, 546, 546, 549, 548, 548, 551, 550,
  550, 553, 552, 552, 555, 554, 554, 557,
  556, 556, 559, 558, 558, 561, 560, 560,
  563, 562, 562, 595, 385, 385, 596, 390,
  390, 598, 393, 393, 599, 394, 394, 601,
  399, 399, 603, 400, 400, 608, 403, 403,
  611, 404, 404, 616, 407, 407, 617, 406,
  406, 623, 412, 412, 626, 413, 413, 629,
  415, 415, 640, 422, 422, 643, 425, 425,
  648, 430, 430, 650, 433, 433, 651, 434,
  434, 658, 439, 439, 837, 921, 921, 940,
  902, 902, 941, 904, 904, 942, 905, 905,
  943, 906, 906, 945, 913, 913, 946, 914,
  914, 947, 915, 915, 948, 916, 916, 949,
  917, 917, 950, 918, 918, 951, 919, 919,
  952, 920, 920, 953, 921, 921, 954, 922,
  922, 955, 923, 923, 956, 924, 924, 957,
  925, 925, 958, 926, 926, 959, 927, 927,
  960, 928, 928, 961, 929, 929, 962, 931,
  931, 963, 931, 931, 964, 932, 932, 965,
  933, 933, 966, 934, 934, 967, 935, 935,
  968, 936, 936, 969, 937, 937, 970, 938,
  938, 971, 939, 939, 972, 908, 908, 973,
  910, 910, 974, 911, 911, 976, 914, 914,
  977, 920, 920, 981, 934, 934, 982, 928,
  928, 985, 984, 984, 987, 986, 986, 989,
  988, 988, 991, 990, 990, 993, 992, 992,
  995, 994, 994, 997, 996, 996, 999, 998,
  998, 1001, 1000, 1000, 1003, 1002, 1002, 1005,
  1004, 1004, 1007, 1006, 1006, 1008, 922, 922,
  1009, 929, 929, 1010, 931, 931, 1013, 917,
  917, 1072, 1040, 1040, 1073, 1041, 1041, 1074,
  1042, 1042, 1075, 1043, 1043, 1076, 1044, 1044,
  1077, 1045, 1045, 1078, 1046, 1046, 1079, 1047,
  1047, 1080, 1048, 1048, 1081, 1049, 1049, 1082,
  1050, 1050, 1083, 1051, 1051, 1084, 1052, 1052,
  1085, 1053, 1053, 1086, 1054, 1054, 1087, 1055,
  1055, 1088, 1056, 1056, 1089, 1057, 1057, 1090,
  1058, 1058, 1091, 1059, 1059, 1092, 1060, 1060,
  1093, 1061, 1061, 1094, 1062, 1062, 1095, 1063,
  1063, 1096, 1064, 1064, 1097, 1065, 1065, 1098,
  1066, 1066, 1099, 1067, 1067, 1100, 1068, 1068,
  1101, 1069, 1069, 1102, 1070, 1070, 1103, 1071,
  1071, 1104, 1024, 1024, 1105, 1025, 1025, 1106,
  1026, 1026, 1107, 1027, 1027, 1108, 1028, 1028,
  1109, 1029, 1029, 1110, 1030, 1030, 1111, 1031,
  1031, 1112, 1032, 1032, 1113, 1033, 1033, 1114,
  1034, 1034, 1115, 1035, 1035, 1116, 1036, 1036,
  1117, 1037, 1037, 1118, 1038, 1038, 1119, 1039,
  1039, 1121, 1120, 1120, 1123, 1122, 1122, 1125,
  1124, 1124, 1127, 1126, 1126, 1129, 1128, 1128,
  1131, 1130, 1130, 1133, 1132, 1132, 1135, 1134,
  1134, 1137, 1136, 1136, 1139, 1138, 1138, 1141,
  1140, 1140, 1143, 1142, 1142, 1145, 1144, 1144,
  1147, 1146, 1146, 1149, 1148, 1148, 1151, 1150,
  1150, 1153, 1152, 1152, 1163, 1162, 1162, 1165,
  1164, 1164, 1167, 1166, 1166, 1169, 1168, 1168,
  1171, 1170, 1170, 1173, 1172, 1172, 1175, 1174,
  1174, 1177, 1176, 1176, 1179, 1178, 1178, 1181,
  1180, 1180, 1183, 1182, 1182, 1185, 1184, 1184,
  1187, 1186, 1186, 1189, 1188, 1188, 1191, 1190,
  1190, 1193, 1192, 1192, 1195, 1194, 1194, 1197,
  1196, 1196, 1199, 1198, 1198, 1201, 1200, 1200,
  1203, 1202, 1202, 1205, 1204, 1204, 1207, 1206,
  1206, 1209, 1208, 1208, 1211, 1210, 1210, 1213,
  1212, 1212, 1215, 1214, 1214, 1218, 1217, 1217,
  1220, 1219, 1219, 1222, 1221, 1221, 1224, 1223,
  1223, 1226, 1225, 1225, 1228, 1227, 1227, 1230,
  1229, 1229, 1233, 1232, 1232, 1235, 1234, 1234,
  1237, 1236, 1236, 1239, 1238, 1238, 1241, 1240,
  1240, 1243, 1242, 1242, 1245, 1244, 1244, 1247,
  1246, 1246, 1249, 1248, 1248, 1251, 1250, 1250,
  1253, 1252, 1252, 1255, 1254, 1254, 1257, 1256,
  1256, 1259, 1258, 1258, 1261, 1260, 1260, 1263,
  1262, 1262, 1265, 1264, 1264, 1267, 1266, 1266,
  1269, 1268, 1268, 1273, 1272, 1272, 1281, 1280,
  1280, 1283, 1282, 1282, 1285, 1284, 1284, 1287,
  1286, 1286, 1289, 1288, 1288, 1291, 1290, 1290,
  1293, 1292, 1292, 1295, 1294, 1294, 1377, 1329,
  1329, 1378, 1330, 1330, 1379, 1331, 1331, 1380,
  1332, 1332, 1381, 1333, 1333, 1382, 1334, 1334,
  1383, 1335, 1335, 1384, 1336, 1336, 1385, 1337,
  1337, 1386, 1338, 1338, 1387, 1339, 1339, 1388,
  1340, 1340, 1389, 1341, 1341, 1390, 1342, 1342,
  1391, 1343, 1343, 1392, 1344, 1344, 1393, 1345,
  1345, 1394, 1346, 1346, 1395, 1347, 1347, 1396,
  1348, 1348, 1397, 1349, 1349, 1398, 1350, 1350,
  1399, 1351, 1351, 1400, 1352, 1352, 1401, 1353,
  1353, 1402, 1354, 1354, 1403, 1355, 1355, 1404,
  1356, 1356, 1405, 1357, 1357, 1406, 1358, 1358,
  1407, 1359, 1359, 1408, 1360, 1360, 1409, 1361,
  1361, 1410, 1362, 1362, 1411, 1363, 1363, 1412,
  1364, 1364, 1413, 1365, 1365, 1414, 1366, 1366,
  7681, 7680, 7680, 7683, 7682, 7682, 7685, 7684,
  7684, 7687, 7686, 7686, 7689, 7688, 7688, 7691,
  7690, 7690, 7693, 7692, 7692, 7695, 7694, 7694,
  7697, 7696, 7696, 7699, 7698, 7698, 7701, 7700,
  7700, 7703, 7702, 7702, 7705, 7704, 7704, 7707,
  7706, 7706, 7709, 7708, 7708, 7711, 7710, 7710,
  7713, 7712, 7712, 7715, 7714, 7714, 7717, 7716,
  7716, 7719, 7718, 7718, 7721, 7720, 7720, 7723,
  7722, 7722, 7725, 7724, 7724, 7727, 7726, 7726,
  7729, 7728, 7728, 7731, 7730, 7730, 7733, 7732,
  7732, 7735, 7734, 7734, 7737, 7736, 7736, 7739,
  7738, 7738, 7741, 7740, 7740, 7743, 7742, 7742,
  7745, 7744, 7744, 7747, 7746, 7746, 7749, 7748,
  7748, 7751, 7750, 7750, 7753, 7752, 7752, 7755,
  7754, 7754, 7757, 7756, 7756, 7759, 7758, 7758,
  7761, 7760, 7760, 7763, 7762, 7762, 7765, 7764,
  7764, 7767, 7766, 7766, 7769, 7768, 7768, 7771,
  7770, 7770, 7773, 7772, 7772, 7775, 7774, 7774,
  7777, 7776, 7776, 7779, 7778, 7778, 7781, 7780,
  7780, 7783, 7782, 7782, 7785, 7784, 7784, 7787,
  7786, 7786, 7789, 7788, 7788, 7791, 7790, 7790,
  7793, 7792, 7792, 7795, 7794, 7794, 7797, 7796,
  7796, 7799, 7798, 7798, 7801, 7800, 7800, 7803,
  7802, 7802, 7805, 7804, 7804, 7807, 7806, 7806,
  7809, 7808, 7808, 7811, 7810, 7810, 7813, 7812,
  7812, 7815, 7814, 7814, 7817, 7816, 7816, 7819,
  7818, 7818, 7821, 7820, 7820, 7823, 7822, 7822,
  7825, 7824, 7824, 7827, 7826, 7826, 7829, 7828,
  7828, 7835, 7776, 7776, 7841, 7840, 7840, 7843,
  7842, 7842, 7845, 7844, 7844, 7847, 7846, 7846,
  7849, 7848, 7848, 7851, 7850, 7850, 7853, 7852,
  7852, 7855, 7854, 7854, 7857, 7856, 7856, 7859,
  7858, 7858, 7861, 7860, 7860, 7863, 7862, 7862,
  7865, 7864, 7864, 7867, 7866, 7866, 7869, 7868,
  7868, 7871, 7870, 7870, 7873, 7872, 7872, 7875,
  7874, 7874, 7877, 7876, 7876, 7879, 7878, 7878,
  7881, 7880, 7880, 7883, 7882, 7882, 7885, 7884,
  7884, 7887, 7886, 7886, 7889, 7888, 7888, 7891,
  7890, 7890, 7893, 7892, 7892, 7895, 7894, 7894,
  7897, 7896, 7896, 7899, 7898, 7898, 7901, 7900,
  7900, 7903, 7902, 7902, 7905, 7904, 7904, 7907,
  7906, 7906, 7909, 7908, 7908, 7911, 7910, 7910,
  7913, 7912, 7912, 7915, 7914, 7914, 7917, 7916,
  7916, 7919, 7918, 7918, 7921, 7920, 7920, 7923,
  7922, 7922, 7925, 7924, 7924, 7927, 7926, 7926,
  7929, 7928, 7928, 7936, 7944, 7944, 7937, 7945,
  7945, 7938, 7946, 7946, 7939, 7947, 7947, 7940,
  7948, 7948, 7941, 7949, 7949, 7942, 7950, 7950,
  7943, 7951, 7951, 7952, 7960, 7960, 7953, 7961,
  7961, 7954, 7962, 7962, 7955, 7963, 7963, 7956,
  7964, 7964, 7957, 7965, 7965, 7968, 7976, 7976,
  7969, 7977, 7977, 7970, 7978, 7978, 7971, 7979,
  7979, 7972, 7980, 7980, 7973, 7981, 7981, 7974,
  7982, 7982, 7975, 7983, 7983, 7984, 7992, 7992,
  7985, 7993, 7993, 7986, 7994, 7994, 7987, 7995,
  7995, 7988, 7996, 7996, 7989, 7997, 7997, 7990,
  7998, 7998, 7991, 7999, 7999, 8000, 8008, 8008,
  8001, 8009, 8009, 8002, 8010, 8010, 8003, 8011,
  8011, 8004, 8012, 8012, 8005, 8013, 8013, 8017,
  8025, 8025, 8019, 8027, 8027, 8021, 8029, 8029,
  8023, 8031, 8031, 8032, 8040, 8040, 8033, 8041,
  8041, 8034, 8042, 8042, 8035, 8043, 8043, 8036,
  8044, 8044, 8037, 8045, 8045, 8038, 8046, 8046,
  8039, 8047, 8047, 8048, 8122, 8122, 8049, 8123,
  8123, 8050, 8136, 8136, 8051, 8137, 8137, 8052,
  8138, 8138, 8053, 8139, 8139, 8054, 8154, 8154,
  8055, 8155, 8155, 8056, 8184, 8184, 8057, 8185,
  8185, 8058, 8170, 8170, 8059, 8171, 8171, 8060,
  8186, 8186, 8061, 8187, 8187, 8064, 8072, 8072,
  8065, 8073, 8073, 8066, 8074, 8074, 8067, 8075,
  8075, 8068, 8076, 8076, 8069, 8077, 8077, 8070,
  8078, 8078, 8071, 8079, 8079, 8080, 8088, 8088,
  8081, 8089, 8089, 8082, 8090, 8090, 8083, 8091,
  8091, 8084, 8092, 8092, 8085, 8093, 8093, 8086,
  8094, 8094, 8087, 8095, 8095, 8096, 8104, 8104,
  8097, 8105, 8105, 8098, 8106, 8106, 8099, 8107,
  8107, 8100, 8108, 8108, 8101, 8109, 8109, 8102,
  8110, 8110, 8103, 8111, 8111, 8112, 8120, 8120,
  8113, 8121, 8121, 8115, 8124, 8124, 8126, 921,
  921, 8131, 8140, 8140, 8144, 8152, 8152, 8145,
  8153, 8153, 8160, 8168, 8168, 8161, 8169, 8169,
  8165, 8172, 8172, 8179, 8188, 8188, 8560, 8544,
  8544, 8561, 8545, 8545, 8562, 8546, 8546, 8563,
  8547, 8547, 8564, 8548, 8548, 8565, 8549, 8549,
  8566, 8550, 8550, 8567, 8551, 8551, 8568, 8552,
  8552, 8569, 8553, 8553, 8570, 8554, 8554, 8571,
  8555, 8555, 8572, 8556, 8556, 8573, 8557, 8557,
  8574, 8558, 8558, 8575, 8559, 8559, 9424, 9398,
  9398, 9425, 9399, 9399, 9426, 9400, 9400, 9427,
  9401, 9401, 9428, 9402, 9402, 9429, 9403, 9403,
  9430, 9404, 9404, 9431, 9405, 9405, 9432, 9406,
  9406, 9433, 9407, 9407, 9434, 9408, 9408, 9435,
  9409, 9409, 9436, 9410, 9410, 9437, 9411, 9411,
  9438, 9412, 9412, 9439, 9413, 9413, 9440, 9414,
  9414, 9441, 9415, 9415, 9442, 9416, 9416, 9443,
  9417, 9417, 9444, 9418, 9418, 9445, 9419, 9419,
  9446, 9420, 9420, 9447, 9421, 9421, 9448, 9422,
  9422, 9449, 9423, 9423, 65345, 65313, 65313, 65346,
  65314, 65314, 65347, 65315, 65315, 65348, 65316, 65316,
  65349, 65317, 65317, 65350, 65318, 65318, 65351, 65319,
  65319, 65352, 65320, 65320, 65353, 65321, 65321, 65354,
  65322, 65322, 65355, 65323, 65323, 65356, 65324, 65324,
  65357, 65325, 65325, 65358, 65326, 65326, 65359, 65327,
  65327, 65360, 65328, 65328, 65361, 65329, 65329, 65362,
  65330, 65330, 65363, 65331, 65331, 65364, 65332, 65332,
  65365, 65333, 65333, 65366, 65334, 65334, 65367, 65335,
  65335, 65368, 65336, 65336, 65369, 65337, 65337, 65370,
  65338, 65338, 66600, 66560, 66560, 66601, 66561, 66561,
  66602, 66562, 66562, 66603, 66563, 66563, 66604, 66564,
  66564, 66605, 66565, 66565, 66606, 66566, 66566, 66607,
  66567, 66567, 66608, 66568, 66568, 66609, 66569, 66569,
  66610, 66570, 66570, 66611, 66571, 66571, 66612, 66572,
  66572, 66613, 66573, 66573, 66614, 66574, 66574, 66615,
  66575, 66575, 66616, 66576, 66576, 66617, 66577, 66577,
  66618, 66578, 66578, 66619, 66579, 66579, 66620, 66580,
  66580, 66621, 66581, 66581, 66622, 66582, 66582, 66623,
  66583, 66583, 66624, 66584, 66584, 66625, 66585, 66585,
  66626, 66586, 66586, 66627, 66587, 66587, 66628, 66588,
  66588, 66629, 66589, 66589, 66630, 66590, 66590, 66631,
  66591, 66591, 66632, 66592, 66592, 66633, 66593, 66593,
  66634, 66594, 66594, 66635, 66595, 66595, 66636, 66596,
  66596, 66637, 66597, 66597, 453, 452, 454, 456,
  455, 457, 459, 458, 460, 498, 497, 499
};

c_global static const krb5_ui_4 _uccomp_size = 3684;

c_global static const krb5_ui_4 _uccomp_data[3684] = {
  8814, 2, 60, 824, 8800, 2, 61, 824,
  8815, 2, 62, 824, 192, 2, 65, 768,
  193, 2, 65, 769, 194, 2, 65, 770,
  195, 2, 65, 771, 256, 2, 65, 772,
  258, 2, 65, 774, 550, 2, 65, 775,
  196, 2, 65, 776, 7842, 2, 65, 777,
  197, 2, 65, 778, 461, 2, 65, 780,
  512, 2, 65, 783, 514, 2, 65, 785,
  7840, 2, 65, 803, 7680, 2, 65, 805,
  260, 2, 65, 808, 7682, 2, 66, 775,
  7684, 2, 66, 803, 7686, 2, 66, 817,
  262, 2, 67, 769, 264, 2, 67, 770,
  266, 2, 67, 775, 268, 2, 67, 780,
  199, 2, 67, 807, 7690, 2, 68, 775,
  270, 2, 68, 780, 7692, 2, 68, 803,
  7696, 2, 68, 807, 7698, 2, 68, 813,
  7694, 2, 68, 817, 200, 2, 69, 768,
  201, 2, 69, 769, 202, 2, 69, 770,
  7868, 2, 69, 771, 274, 2, 69, 772,
  276, 2, 69, 774, 278, 2, 69, 775,
  203, 2, 69, 776, 7866, 2, 69, 777,
  282, 2, 69, 780, 516, 2, 69, 783,
  518, 2, 69, 785, 7864, 2, 69, 803,
  552, 2, 69, 807, 280, 2, 69, 808,
  7704, 2, 69, 813, 7706, 2, 69, 816,
  7710, 2, 70, 775, 500, 2, 71, 769,
  284, 2, 71, 770, 7712, 2, 71, 772,
  286, 2, 71, 774, 288, 2, 71, 775,
  486, 2, 71, 780, 290, 2, 71, 807,
  292, 2, 72, 770, 7714, 2, 72, 775,
  7718, 2, 72, 776, 542, 2, 72, 780,
  7716, 2, 72, 803, 7720, 2, 72, 807,
  7722, 2, 72, 814, 204, 2, 73, 768,
  205, 2, 73, 769, 206, 2, 73, 770,
  296, 2, 73, 771, 298, 2, 73, 772,
  300, 2, 73, 774, 304, 2, 73, 775,
  207, 2, 73, 776, 7880, 2, 73, 777,
  463, 2, 73, 780, 520, 2, 73, 783,
  522, 2, 73, 785, 7882, 2, 73, 803,
  302, 2, 73, 808, 7724, 2, 73, 816,
  308, 2, 74, 770, 7728, 2, 75, 769,
  488, 2, 75, 780, 7730, 2, 75, 803,
  310, 2, 75, 807, 7732, 2, 75, 817,
  313, 2, 76, 769, 317, 2, 76, 780,
  7734, 2, 76, 803, 315, 2, 76, 807,
  7740, 2, 76, 813, 7738, 2, 76, 817,
  7742, 2, 77, 769, 7744, 2, 77, 775,
  7746, 2, 77, 803, 504, 2, 78, 768,
  323, 2, 78, 769, 209, 2, 78, 771,
  7748, 2, 78, 775, 327, 2, 78, 780,
  7750, 2, 78, 803, 325, 2, 78, 807,
  7754, 2, 78, 813, 7752, 2, 78, 817,
  210, 2, 79, 768, 211, 2, 79, 769,
  212, 2, 79, 770, 213, 2, 79, 771,
  332, 2, 79, 772, 334, 2, 79, 774,
  558, 2, 79, 775, 214, 2, 79, 776,
  7886, 2, 79, 777, 336, 2, 79, 779,
  465, 2, 79, 780, 524, 2, 79, 783,
  526, 2, 79, 785, 416, 2, 79, 795,
  7884, 2, 79, 803, 490, 2, 79, 808,
  7764, 2, 80, 769, 7766, 2, 80, 775,
  340, 2, 82, 769, 7768, 2, 82, 775,
  344, 2, 82, 780, 528, 2, 82, 783,
  530, 2, 82, 785, 7770, 2, 82, 803,
  342, 2, 82, 807, 7774, 2, 82, 817,
  346, 2, 83, 769, 348, 2, 83, 770,
  7776, 2, 83, 775, 352, 2, 83, 780,
  7778, 2, 83, 803, 536, 2, 83, 806,
  350, 2, 83, 807, 7786, 2, 84, 775,
  356, 2, 84, 780, 7788, 2, 84, 803,
  538, 2, 84, 806, 354, 2, 84, 807,
  7792, 2, 84, 813, 7790, 2, 84, 817,
  217, 2, 85, 768, 218, 2, 85, 769,
  219, 2, 85, 770, 360, 2, 85, 771,
  362, 2, 85, 772, 364, 2, 85, 774,
  220, 2, 85, 776, 7910, 2, 85, 777,
  366, 2, 85, 778, 368, 2, 85, 779,
  467, 2, 85, 780, 532, 2, 85, 783,
  534, 2, 85, 785, 431, 2, 85, 795,
  7908, 2, 85, 803, 7794, 2, 85, 804,
  370, 2, 85, 808, 7798, 2, 85, 813,
  7796, 2, 85, 816, 7804, 2, 86, 771,
  7806, 2, 86, 803, 7808, 2, 87, 768,
  7810, 2, 87, 769, 372, 2, 87, 770,
  7814, 2, 87, 775, 7812, 2, 87, 776,
  7816, 2, 87, 803, 7818, 2, 88, 775,
  7820, 2, 88, 776, 7922, 2, 89, 768,
  221, 2, 89, 769, 374, 2, 89, 770,
  7928, 2, 89, 771, 562, 2, 89, 772,
  7822, 2, 89, 775, 376, 2, 89, 776,
  7926, 2, 89, 777, 7924, 2, 89, 803,
  377, 2, 90, 769, 7824, 2, 90, 770,
  379, 2, 90, 775, 381, 2, 90, 780,
  7826, 2, 90, 803, 7828, 2, 90, 817,
  224, 2, 97, 768, 225, 2, 97, 769,
  226, 2, 97, 770, 227, 2, 97, 771,
  257, 2, 97, 772, 259, 2, 97, 774,
  551, 2, 97, 775, 228, 2, 97, 776,
  7843, 2, 97, 777, 229, 2, 97, 778,
  462, 2, 97, 780, 513, 2, 97, 783,
  515, 2, 97, 785, 7841, 2, 97, 803,
  7681, 2, 97, 805, 261, 2, 97, 808,
  7683, 2, 98, 775, 7685, 2, 98, 803,
  7687, 2, 98, 817, 263, 2, 99, 769,
  265, 2, 99, 770, 267, 2, 99, 775,
  269, 2, 99, 780, 231, 2, 99, 807,
  7691, 2, 100, 775, 271, 2, 100, 780,
  7693, 2, 100, 803, 7697, 2, 100, 807,
  7699, 2, 100, 813, 7695, 2, 100, 817,
  232, 2, 101, 768, 233, 2, 101, 769,
  234, 2, 101, 770, 7869, 2, 101, 771,
  275, 2, 101, 772, 277, 2, 101, 774,
  279, 2, 101, 775, 235, 2, 101, 776,
  7867, 2, 101, 777, 283, 2, 101, 780,
  517, 2, 101, 783, 519, 2, 101, 785,
  7865, 2, 101, 803, 553, 2, 101, 807,
  281, 2, 101, 808, 7705, 2, 101, 813,
  7707, 2, 101, 816, 7711, 2, 102, 775,
  501, 2, 103, 769, 285, 2, 103, 770,
  7713, 2, 103, 772, 287, 2, 103, 774,
  289, 2, 103, 775, 487, 2, 103, 780,
  291, 2, 103, 807, 293, 2, 104, 770,
  7715, 2, 104, 775, 7719, 2, 104, 776,
  543, 2, 104, 780, 7717, 2, 104, 803,
  7721, 2, 104, 807, 7723, 2, 104, 814,
  7830, 2, 104, 817, 236, 2, 105, 768,
  237, 2, 105, 769, 238, 2, 105, 770,
  297, 2, 105, 771, 299, 2, 105, 772,
  301, 2, 105, 774, 239, 2, 105, 776,
  7881, 2, 105, 777, 464, 2, 105, 780,
  521, 2, 105, 783, 523, 2, 105, 785,
  7883, 2, 105, 803, 303, 2, 105, 808,
  7725, 2, 105, 816, 309, 2, 106, 770,
  496, 2, 106, 780, 7729, 2, 107, 769,
  489, 2, 107, 780, 7731, 2, 107, 803,
  311, 2, 107, 807, 7733, 2, 107, 817,
  314, 2, 108, 769, 318, 2, 108, 780,
  7735, 2, 108, 803, 316, 2, 108, 807,
  7741, 2, 108, 813, 7739, 2, 108, 817,
  7743, 2, 109, 769, 7745, 2, 109, 775,
  7747, 2, 109, 803, 505, 2, 110, 768,
  324, 2, 110, 769, 241, 2, 110, 771,
  7749, 2, 110, 775, 328, 2, 110, 780,
  7751, 2, 110, 803, 326, 2, 110, 807,
  7755, 2, 110, 813, 7753, 2, 110, 817,
  242, 2, 111, 768, 243, 2, 111, 769,
  244, 2, 111, 770, 245, 2, 111, 771,
  333, 2, 111, 772, 335, 2, 111, 774,
  559, 2, 111, 775, 246, 2, 111, 776,
  7887, 2, 111, 777, 337, 2, 111, 779,
  466, 2, 111, 780, 525, 2, 111, 783,
  527, 2, 111, 785, 417, 2, 111, 795,
  7885, 2, 111, 803, 491, 2, 111, 808,
  7765, 2, 112, 769, 7767, 2, 112, 775,
  341, 2, 114, 769, 7769, 2, 114, 775,
  345, 2, 114, 780, 529, 2, 114, 783,
  531, 2, 114, 785, 7771, 2, 114, 803,
  343, 2, 114, 807, 7775, 2, 114, 817,
  347, 2, 115, 769, 349, 2, 115, 770,
  7777, 2, 115, 775, 353, 2, 115, 780,
  7779, 2, 115, 803, 537, 2, 115, 806,
  351, 2, 115, 807, 7787, 2, 116, 775,
  7831, 2, 116, 776, 357, 2, 116, 780,
  7789, 2, 116, 803, 539, 2, 116, 806,
  355, 2, 116, 807, 7793, 2, 116, 813,
  7791, 2, 116, 817, 249, 2, 117, 768,
  250, 2, 117, 769, 251, 2, 117, 770,
  361, 2, 117, 771, 363, 2, 117, 772,
  365, 2, 117, 774, 252, 2, 117, 776,
  7911, 2, 117, 777, 367, 2, 117, 778,
  369, 2, 117, 779, 468, 2, 117, 780,
  533, 2, 117, 783, 535, 2, 117, 785,
  432, 2, 117, 795, 7909, 2, 117, 803,
  7795, 2, 117, 804, 371, 2, 117, 808,
  7799, 2, 117, 813, 7797, 2, 117, 816,
  7805, 2, 118, 771, 7807, 2, 118, 803,
  7809, 2, 119, 768, 7811, 2, 119, 769,
  373, 2, 119, 770, 7815, 2, 119, 775,
  7813, 2, 119, 776, 7832, 2, 119, 778,
  7817, 2, 119, 803, 7819, 2, 120, 775,
  7821, 2, 120, 776, 7923, 2, 121, 768,
  253, 2, 121, 769, 375, 2, 121, 770,
  7929, 2, 121, 771, 563, 2, 121, 772,
  7823, 2, 121, 775, 255, 2, 121, 776,
  7927, 2, 121, 777, 7833, 2, 121, 778,
  7925, 2, 121, 803, 378, 2, 122, 769,
  7825, 2, 122, 770, 380, 2, 122, 775,
  382, 2, 122, 780, 7827, 2, 122, 803,
  7829, 2, 122, 817, 8173, 2, 168, 768,
  901, 2, 168, 769, 8129, 2, 168, 834,
  7846, 2, 194, 768, 7844, 2, 194, 769,
  7850, 2, 194, 771, 7848, 2, 194, 777,
  478, 2, 196, 772, 506, 2, 197, 769,
  508, 2, 198, 769, 482, 2, 198, 772,
  7688, 2, 199, 769, 7872, 2, 202, 768,
  7870, 2, 202, 769, 7876, 2, 202, 771,
  7874, 2, 202, 777, 7726, 2, 207, 769,
  7890, 2, 212, 768, 7888, 2, 212, 769,
  7894, 2, 212, 771, 7892, 2, 212, 777,
  7756, 2, 213, 769, 556, 2, 213, 772,
  7758, 2, 213, 776, 554, 2, 214, 772,
  510, 2, 216, 769, 475, 2, 220, 768,
  471, 2, 220, 769, 469, 2, 220, 772,
  473, 2, 220, 780, 7847, 2, 226, 768,
  7845, 2, 226, 769, 7851, 2, 226, 771,
  7849, 2, 226, 777, 479, 2, 228, 772,
  507, 2, 229, 769, 509, 2, 230, 769,
  483, 2, 230, 772, 7689, 2, 231, 769,
  7873, 2, 234, 768, 7871, 2, 234, 769,
  7877, 2, 234, 771, 7875, 2, 234, 777,
  7727, 2, 239, 769, 7891, 2, 244, 768,
  7889, 2, 244, 769, 7895, 2, 244, 771,
  7893, 2, 244, 777, 7757, 2, 245, 769,
  557, 2, 245, 772, 7759, 2, 245, 776,
  555, 2, 246, 772, 511, 2, 248, 769,
  476, 2, 252, 768, 472, 2, 252, 769,
  470, 2, 252, 772, 474, 2, 252, 780,
  7856, 2, 258, 768, 7854, 2, 258, 769,
  7860, 2, 258, 771, 7858, 2, 258, 777,
  7857, 2, 259, 768, 7855, 2, 259, 769,
  7861, 2, 259, 771, 7859, 2, 259, 777,
  7700, 2, 274, 768, 7702, 2, 274, 769,
  7701, 2, 275, 768, 7703, 2, 275, 769,
  7760, 2, 332, 768, 7762, 2, 332, 769,
  7761, 2, 333, 768, 7763, 2, 333, 769,
  7780, 2, 346, 775, 7781, 2, 347, 775,
  7782, 2, 352, 775, 7783, 2, 353, 775,
  7800, 2, 360, 769, 7801, 2, 361, 769,
  7802, 2, 362, 776, 7803, 2, 363, 776,
  7835, 2, 383, 775, 7900, 2, 416, 768,
  7898, 2, 416, 769, 7904, 2, 416, 771,
  7902, 2, 416, 777, 7906, 2, 416, 803,
  7901, 2, 417, 768, 7899, 2, 417, 769,
  7905, 2, 417, 771, 7903, 2, 417, 777,
  7907, 2, 417, 803, 7914, 2, 431, 768,
  7912, 2, 431, 769, 7918, 2, 431, 771,
  7916, 2, 431, 777, 7920, 2, 431, 803,
  7915, 2, 432, 768, 7913, 2, 432, 769,
  7919, 2, 432, 771, 7917, 2, 432, 777,
  7921, 2, 432, 803, 494, 2, 439, 780,
  492, 2, 490, 772, 493, 2, 491, 772,
  480, 2, 550, 772, 481, 2, 551, 772,
  7708, 2, 552, 774, 7709, 2, 553, 774,
  560, 2, 558, 772, 561, 2, 559, 772,
  495, 2, 658, 780, 836, 2, 776, 769,
  8122, 2, 913, 768, 902, 2, 913, 769,
  8121, 2, 913, 772, 8120, 2, 913, 774,
  7944, 2, 913, 787, 7945, 2, 913, 788,
  8124, 2, 913, 837, 8136, 2, 917, 768,
  904, 2, 917, 769, 7960, 2, 917, 787,
  7961, 2, 917, 788, 8138, 2, 919, 768,
  905, 2, 919, 769, 7976, 2, 919, 787,
  7977, 2, 919, 788, 8140, 2, 919, 837,
  8154, 2, 921, 768, 906, 2, 921, 769,
  8153, 2, 921, 772, 8152, 2, 921, 774,
  938, 2, 921, 776, 7992, 2, 921, 787,
  7993, 2, 921, 788, 8184, 2, 927, 768,
  908, 2, 927, 769, 8008, 2, 927, 787,
  8009, 2, 927, 788, 8172, 2, 929, 788,
  8170, 2, 933, 768, 910, 2, 933, 769,
  8169, 2, 933, 772, 8168, 2, 933, 774,
  939, 2, 933, 776, 8025, 2, 933, 788,
  8186, 2, 937, 768, 911, 2, 937, 769,
  8040, 2, 937, 787, 8041, 2, 937, 788,
  8188, 2, 937, 837, 8116, 2, 940, 837,
  8132, 2, 942, 837, 8048, 2, 945, 768,
  940, 2, 945, 769, 8113, 2, 945, 772,
  8112, 2, 945, 774, 7936, 2, 945, 787,
  7937, 2, 945, 788, 8118, 2, 945, 834,
  8115, 2, 945, 837, 8050, 2, 949, 768,
  941, 2, 949, 769, 7952, 2, 949, 787,
  7953, 2, 949, 788, 8052, 2, 951, 768,
  942, 2, 951, 769, 7968, 2, 951, 787,
  7969, 2, 951, 788, 8134, 2, 951, 834,
  8131, 2, 951, 837, 8054, 2, 953, 768,
  943, 2, 953, 769, 8145, 2, 953, 772,
  8144, 2, 953, 774, 970, 2, 953, 776,
  7984, 2, 953, 787, 7985, 2, 953, 788,
  8150, 2, 953, 834, 8056, 2, 959, 768,
  972, 2, 959, 769, 8000, 2, 959, 787,
  8001, 2, 959, 788, 8164, 2, 961, 787,
  8165, 2, 961, 788, 8058, 2, 965, 768,
  973, 2, 965, 769, 8161, 2, 965, 772,
  8160, 2, 965, 774, 971, 2, 965, 776,
  8016, 2, 965, 787, 8017, 2, 965, 788,
  8166, 2, 965, 834, 8060, 2, 969, 768,
  974, 2, 969, 769, 8032, 2, 969, 787,
  8033, 2, 969, 788, 8182, 2, 969, 834,
  8179, 2, 969, 837, 8146, 2, 970, 768,
  912, 2, 970, 769, 8151, 2, 970, 834,
  8162, 2, 971, 768, 944, 2, 971, 769,
  8167, 2, 971, 834, 8180, 2, 974, 837,
  979, 2, 978, 769, 980, 2, 978, 776,
  1031, 2, 1030, 776, 1232, 2, 1040, 774,
  1234, 2, 1040, 776, 1027, 2, 1043, 769,
  1024, 2, 1045, 768, 1238, 2, 1045, 774,
  1025, 2, 1045, 776, 1217, 2, 1046, 774,
  1244, 2, 1046, 776, 1246, 2, 1047, 776,
  1037, 2, 1048, 768, 1250, 2, 1048, 772,
  1049, 2, 1048, 774, 1252, 2, 1048, 776,
  1036, 2, 1050, 769, 1254, 2, 1054, 776,
  1262, 2, 1059, 772, 1038, 2, 1059, 774,
  1264, 2, 1059, 776, 1266, 2, 1059, 779,
  1268, 2, 1063, 776, 1272, 2, 1067, 776,
  1260, 2, 1069, 776, 1233, 2, 1072, 774,
  1235, 2, 1072, 776, 1107, 2, 1075, 769,
  1104, 2, 1077, 768, 1239, 2, 1077, 774,
  1105, 2, 1077, 776, 1218, 2, 1078, 774,
  1245, 2, 1078, 776, 1247, 2, 1079, 776,
  1117, 2, 1080, 768, 1251, 2, 1080, 772,
  1081, 2, 1080, 774, 1253, 2, 1080, 776,
  1116, 2, 1082, 769, 1255, 2, 1086, 776,
  1263, 2, 1091, 772, 1118, 2, 1091, 774,
  1265, 2, 1091, 776, 1267, 2, 1091, 779,
  1269, 2, 1095, 776, 1273, 2, 1099, 776,
  1261, 2, 1101, 776, 1111, 2, 1110, 776,
  1142, 2, 1140, 783, 1143, 2, 1141, 783,
  1242, 2, 1240, 776, 1243, 2, 1241, 776,
  1258, 2, 1256, 776, 1259, 2, 1257, 776,
  1570, 2, 1575, 1619, 1571, 2, 1575, 1620,
  1573, 2, 1575, 1621, 1572, 2, 1608, 1620,
  1574, 2, 1610, 1620, 1730, 2, 1729, 1620,
  1747, 2, 1746, 1620, 1728, 2, 1749, 1620,
  2345, 2, 2344, 2364, 2353, 2, 2352, 2364,
  2356, 2, 2355, 2364, 2507, 2, 2503, 2494,
  2508, 2, 2503, 2519, 2891, 2, 2887, 2878,
  2888, 2, 2887, 2902, 2892, 2, 2887, 2903,
  2964, 2, 2962, 3031, 3018, 2, 3014, 3006,
  3020, 2, 3014, 3031, 3019, 2, 3015, 3006,
  3144, 2, 3142, 3158, 3264, 2, 3263, 3285,
  3274, 2, 3270, 3266, 3271, 2, 3270, 3285,
  3272, 2, 3270, 3286, 3275, 2, 3274, 3285,
  3402, 2, 3398, 3390, 3404, 2, 3398, 3415,
  3403, 2, 3399, 3390, 3546, 2, 3545, 3530,
  3548, 2, 3545, 3535, 3550, 2, 3545, 3551,
  3549, 2, 3548, 3530, 3955, 2, 3953, 3954,
  3957, 2, 3953, 3956, 3969, 2, 3953, 3968,
  4134, 2, 4133, 4142, 7736, 2, 7734, 772,
  7737, 2, 7735, 772, 7772, 2, 7770, 772,
  7773, 2, 7771, 772, 7784, 2, 7778, 775,
  7785, 2, 7779, 775, 7852, 2, 7840, 770,
  7862, 2, 7840, 774, 7853, 2, 7841, 770,
  7863, 2, 7841, 774, 7878, 2, 7864, 770,
  7879, 2, 7865, 770, 7896, 2, 7884, 770,
  7897, 2, 7885, 770, 7938, 2, 7936, 768,
  7940, 2, 7936, 769, 7942, 2, 7936, 834,
  8064, 2, 7936, 837, 7939, 2, 7937, 768,
  7941, 2, 7937, 769, 7943, 2, 7937, 834,
  8065, 2, 7937, 837, 8066, 2, 7938, 837,
  8067, 2, 7939, 837, 8068, 2, 7940, 837,
  8069, 2, 7941, 837, 8070, 2, 7942, 837,
  8071, 2, 7943, 837, 7946, 2, 7944, 768,
  7948, 2, 7944, 769, 7950, 2, 7944, 834,
  8072, 2, 7944, 837, 7947, 2, 7945, 768,
  7949, 2, 7945, 769, 7951, 2, 7945, 834,
  8073, 2, 7945, 837, 8074, 2, 7946, 837,
  8075, 2, 7947, 837, 8076, 2, 7948, 837,
  8077, 2, 7949, 837, 8078, 2, 7950, 837,
  8079, 2, 7951, 837, 7954, 2, 7952, 768,
  7956, 2, 7952, 769, 7955, 2, 7953, 768,
  7957, 2, 7953, 769, 7962, 2, 7960, 768,
  7964, 2, 7960, 769, 7963, 2, 7961, 768,
  7965, 2, 7961, 769, 7970, 2, 7968, 768,
  7972, 2, 7968, 769, 7974, 2, 7968, 834,
  8080, 2, 7968, 837, 7971, 2, 7969, 768,
  7973, 2, 7969, 769, 7975, 2, 7969, 834,
  8081, 2, 7969, 837, 8082, 2, 7970, 837,
  8083, 2, 7971, 837, 8084, 2, 7972, 837,
  8085, 2, 7973, 837, 8086, 2, 7974, 837,
  8087, 2, 7975, 837, 7978, 2, 7976, 768,
  7980, 2, 7976, 769, 7982, 2, 7976, 834,
  8088, 2, 7976, 837, 7979, 2, 7977, 768,
  7981, 2, 7977, 769, 7983, 2, 7977, 834,
  8089, 2, 7977, 837, 8090, 2, 7978, 837,
  8091, 2, 7979, 837, 8092, 2, 7980, 837,
  8093, 2, 7981, 837, 8094, 2, 7982, 837,
  8095, 2, 7983, 837, 7986, 2, 7984, 768,
  7988, 2, 7984, 769, 7990, 2, 7984, 834,
  7987, 2, 7985, 768, 7989, 2, 7985, 769,
  7991, 2, 7985, 834, 7994, 2, 7992, 768,
  7996, 2, 7992, 769, 7998, 2, 7992, 834,
  7995, 2, 7993, 768, 7997, 2, 7993, 769,
  7999, 2, 7993, 834, 8002, 2, 8000, 768,
  8004, 2, 8000, 769, 8003, 2, 8001, 768,
  8005, 2, 8001, 769, 8010, 2, 8008, 768,
  8012, 2, 8008, 769, 8011, 2, 8009, 768,
  8013, 2, 8009, 769, 8018, 2, 8016, 768,
  8020, 2, 8016, 769, 8022, 2, 8016, 834,
  8019, 2, 8017, 768, 8021, 2, 8017, 769,
  8023, 2, 8017, 834, 8027, 2, 8025, 768,
  8029, 2, 8025, 769, 8031, 2, 8025, 834,
  8034, 2, 8032, 768, 8036, 2, 8032, 769,
  8038, 2, 8032, 834, 8096, 2, 8032, 837,
  8035, 2, 8033, 768, 8037, 2, 8033, 769,
  8039, 2, 8033, 834, 8097, 2, 8033, 837,
  8098, 2, 8034, 837, 8099, 2, 8035, 837,
  8100, 2, 8036, 837, 8101, 2, 8037, 837,
  8102, 2, 8038, 837, 8103, 2, 8039, 837,
  8042, 2, 8040, 768, 8044, 2, 8040, 769,
  8046, 2, 8040, 834, 8104, 2, 8040, 837,
  8043, 2, 8041, 768, 8045, 2, 8041, 769,
  8047, 2, 8041, 834, 8105, 2, 8041, 837,
  8106, 2, 8042, 837, 8107, 2, 8043, 837,
  8108, 2, 8044, 837, 8109, 2, 8045, 837,
  8110, 2, 8046, 837, 8111, 2, 8047, 837,
  8114, 2, 8048, 837, 8130, 2, 8052, 837,
  8178, 2, 8060, 837, 8119, 2, 8118, 837,
  8141, 2, 8127, 768, 8142, 2, 8127, 769,
  8143, 2, 8127, 834, 8135, 2, 8134, 837,
  8183, 2, 8182, 837, 8157, 2, 8190, 768,
  8158, 2, 8190, 769, 8159, 2, 8190, 834,
  8602, 2, 8592, 824, 8603, 2, 8594, 824,
  8622, 2, 8596, 824, 8653, 2, 8656, 824,
  8655, 2, 8658, 824, 8654, 2, 8660, 824,
  8708, 2, 8707, 824, 8713, 2, 8712, 824,
  8716, 2, 8715, 824, 8740, 2, 8739, 824,
  8742, 2, 8741, 824, 8769, 2, 8764, 824,
  8772, 2, 8771, 824, 8775, 2, 8773, 824,
  8777, 2, 8776, 824, 8813, 2, 8781, 824,
  8802, 2, 8801, 824, 8816, 2, 8804, 824,
  8817, 2, 8805, 824, 8820, 2, 8818, 824,
  8821, 2, 8819, 824, 8824, 2, 8822, 824,
  8825, 2, 8823, 824, 8832, 2, 8826, 824,
  8833, 2, 8827, 824, 8928, 2, 8828, 824,
  8929, 2, 8829, 824, 8836, 2, 8834, 824,
  8837, 2, 8835, 824, 8840, 2, 8838, 824,
  8841, 2, 8839, 824, 8930, 2, 8849, 824,
  8931, 2, 8850, 824, 8876, 2, 8866, 824,
  8877, 2, 8872, 824, 8878, 2, 8873, 824,
  8879, 2, 8875, 824, 8938, 2, 8882, 824,
  8939, 2, 8883, 824, 8940, 2, 8884, 824,
  8941, 2, 8885, 824, 12436, 2, 12358, 12441,
  12364, 2, 12363, 12441, 12366, 2, 12365, 12441,
  12368, 2, 12367, 12441, 12370, 2, 12369, 12441,
  12372, 2, 12371, 12441, 12374, 2, 12373, 12441,
  12376, 2, 12375, 12441, 12378, 2, 12377, 12441,
  12380, 2, 12379, 12441, 12382, 2, 12381, 12441,
  12384, 2, 12383, 12441, 12386, 2, 12385, 12441,
  12389, 2, 12388, 12441, 12391, 2, 12390, 12441,
  12393, 2, 12392, 12441, 12400, 2, 12399, 12441,
  12401, 2, 12399, 12442, 12403, 2, 12402, 12441,
  12404, 2, 12402, 12442, 12406, 2, 12405, 12441,
  12407, 2, 12405, 12442, 12409, 2, 12408, 12441,
  12410, 2, 12408, 12442, 12412, 2, 12411, 12441,
  12413, 2, 12411, 12442, 12446, 2, 12445, 12441,
  12532, 2, 12454, 12441, 12460, 2, 12459, 12441,
  12462, 2, 12461, 12441, 12464, 2, 12463, 12441,
  12466, 2, 12465, 12441, 12468, 2, 12467, 12441,
  12470, 2, 12469, 12441, 12472, 2, 12471, 12441,
  12474, 2, 12473, 12441, 12476, 2, 12475, 12441,
  12478, 2, 12477, 12441, 12480, 2, 12479, 12441,
  12482, 2, 12481, 12441, 12485, 2, 12484, 12441,
  12487, 2, 12486, 12441, 12489, 2, 12488, 12441,
  12496, 2, 12495, 12441, 12497, 2, 12495, 12442,
  12499, 2, 12498, 12441, 12500, 2, 12498, 12442,
  12502, 2, 12501, 12441, 12503, 2, 12501, 12442,
  12505, 2, 12504, 12441, 12506, 2, 12504, 12442,
  12508, 2, 12507, 12441, 12509, 2, 12507, 12442,
  12535, 2, 12527, 12441, 12536, 2, 12528, 12441,
  12537, 2, 12529, 12441, 12538, 2, 12530, 12441,
  12542, 2, 12541, 12441
};

c_global static const krb5_ui_4 _ucdcmp_size = 3848;

c_global static const krb5_ui_4 _ucdcmp_nodes[3849] = {
  192, 0, 193, 2, 194, 4, 195, 6,
  196, 8, 197, 10, 199, 12, 200, 14,
  201, 16, 202, 18, 203, 20, 204, 22,
  205, 24, 206, 26, 207, 28, 209, 30,
  210, 32, 211, 34, 212, 36, 213, 38,
  214, 40, 217, 42, 218, 44, 219, 46,
  220, 48, 221, 50, 224, 52, 225, 54,
  226, 56, 227, 58, 228, 60, 229, 62,
  231, 64, 232, 66, 233, 68, 234, 70,
  235, 72, 236, 74, 237, 76, 238, 78,
  239, 80, 241, 82, 242, 84, 243, 86,
  244, 88, 245, 90, 246, 92, 249, 94,
  250, 96, 251, 98, 252, 100, 253, 102,
  255, 104, 256, 106, 257, 108, 258, 110,
  259, 112, 260, 114, 261, 116, 262, 118,
  263, 120, 264, 122, 265, 124, 266, 126,
  267, 128, 268, 130, 269, 132, 270, 134,
  271, 136, 274, 138, 275, 140, 276, 142,
  277, 144, 278, 146, 279, 148, 280, 150,
  281, 152, 282, 154, 283, 156, 284, 158,
  285, 160, 286, 162, 287, 164, 288, 166,
  289, 168, 290, 170, 291, 172, 292, 174,
  293, 176, 296, 178, 297, 180, 298, 182,
  299, 184, 300, 186, 301, 188, 302, 190,
  303, 192, 304, 194, 308, 196, 309, 198,
  310, 200, 311, 202, 313, 204, 314, 206,
  315, 208, 316, 210, 317, 212, 318, 214,
  323, 216, 324, 218, 325, 220, 326, 222,
  327, 224, 328, 226, 332, 228, 333, 230,
  334, 232, 335, 234, 336, 236, 337, 238,
  340, 240, 341, 242, 342, 244, 343, 246,
  344, 248, 345, 250, 346, 252, 347, 254,
  348, 256, 349, 258, 350, 260, 351, 262,
  352, 264, 353, 266, 354, 268, 355, 270,
  356, 272, 357, 274, 360, 276, 361, 278,
  362, 280, 363, 282, 364, 284, 365, 286,
  366, 288, 367, 290, 368, 292, 369, 294,
  370, 296, 371, 298, 372, 300, 373, 302,
  374, 304, 375, 306, 376, 308, 377, 310,
  378, 312, 379, 314, 380, 316, 381, 318,
  382, 320, 416, 322, 417, 324, 431, 326,
  432, 328, 461, 330, 462, 332, 463, 334,
  464, 336, 465, 338, 466, 340, 467, 342,
  468, 344, 469, 346, 470, 349, 471, 352,
  472, 355, 473, 358, 474, 361, 475, 364,
  476, 367, 478, 370, 479, 373, 480, 376,
  481, 379, 482, 382, 483, 384, 486, 386,
  487, 388, 488, 390, 489, 392, 490, 394,
  491, 396, 492, 398, 493, 401, 494, 404,
  495, 406, 496, 408, 500, 410, 501, 412,
  504, 414, 505, 416, 506, 418, 507, 421,
  508, 424, 509, 426, 510, 428, 511, 430,
  512, 432, 513, 434, 514, 436, 515, 438,
  516, 440, 517, 442, 518, 444, 519, 446,
  520, 448, 521, 450, 522, 452, 523, 454,
  524, 456, 525, 458, 526, 460, 527, 462,
  528, 464, 529, 466, 530, 468, 531, 470,
  532, 472, 533, 474, 534, 476, 535, 478,
  536, 480, 537, 482, 538, 484, 539, 486,
  542, 488, 543, 490, 550, 492, 551, 494,
  552, 496, 553, 498, 554, 500, 555, 503,
  556, 506, 557, 509, 558, 512, 559, 514,
  560, 516, 561, 519, 562, 522, 563, 524,
  832, 526, 833, 527, 835, 528, 836, 529,
  884, 531, 894, 532, 901, 533, 902, 535,
  903, 537, 904, 538, 905, 540, 906, 542,
  908, 544, 910, 546, 911, 548, 912, 550,
  938, 553, 939, 555, 940, 557, 941, 559,
  942, 561, 943, 563, 944, 565, 970, 568,
  971, 570, 972, 572, 973, 574, 974, 576,
  979, 578, 980, 580, 1024, 582, 1025, 584,
  1027, 586, 1031, 588, 1036, 590, 1037, 592,
  1038, 594, 1049, 596, 1081, 598, 1104, 600,
  1105, 602, 1107, 604, 1111, 606, 1116, 608,
  1117, 610, 1118, 612, 1142, 614, 1143, 616,
  1217, 618, 1218, 620, 1232, 622, 1233, 624,
  1234, 626, 1235, 628, 1238, 630, 1239, 632,
  1242, 634, 1243, 636, 1244, 638, 1245, 640,
  1246, 642, 1247, 644, 1250, 646, 1251, 648,
  1252, 650, 1253, 652, 1254, 654, 1255, 656,
  1258, 658, 1259, 660, 1260, 662, 1261, 664,
  1262, 666, 1263, 668, 1264, 670, 1265, 672,
  1266, 674, 1267, 676, 1268, 678, 1269, 680,
  1272, 682, 1273, 684, 1570, 686, 1571, 688,
  1572, 690, 1573, 692, 1574, 694, 1728, 696,
  1730, 698, 1747, 700, 2345, 702, 2353, 704,
  2356, 706, 2392, 708, 2393, 710, 2394, 712,
  2395, 714, 2396, 716, 2397, 718, 2398, 720,
  2399, 722, 2507, 724, 2508, 726, 2524, 728,
  2525, 730, 2527, 732, 2611, 734, 2614, 736,
  2649, 738, 2650, 740, 2651, 742, 2654, 744,
  2888, 746, 2891, 748, 2892, 750, 2908, 752,
  2909, 754, 2964, 756, 3018, 758, 3019, 760,
  3020, 762, 3144, 764, 3264, 766, 3271, 768,
  3272, 770, 3274, 772, 3275, 774, 3402, 777,
  3403, 779, 3404, 781, 3546, 783, 3548, 785,
  3549, 787, 3550, 790, 3907, 792, 3917, 794,
  3922, 796, 3927, 798, 3932, 800, 3945, 802,
  3955, 804, 3957, 806, 3958, 808, 3960, 810,
  3969, 812, 3987, 814, 3997, 816, 4002, 818,
  4007, 820, 4012, 822, 4025, 824, 4134, 826,
  7680, 828, 7681, 830, 7682, 832, 7683, 834,
  7684, 836, 7685, 838, 7686, 840, 7687, 842,
  7688, 844, 7689, 847, 7690, 850, 7691, 852,
  7692, 854, 7693, 856, 7694, 858, 7695, 860,
  7696, 862, 7697, 864, 7698, 866, 7699, 868,
  7700, 870, 7701, 873, 7702, 876, 7703, 879,
  7704, 882, 7705, 884, 7706, 886, 7707, 888,
  7708, 890, 7709, 893, 7710, 896, 7711, 898,
  7712, 900, 7713, 902, 7714, 904, 7715, 906,
  7716, 908, 7717, 910, 7718, 912, 7719, 914,
  7720, 916, 7721, 918, 7722, 920, 7723, 922,
  7724, 924, 7725, 926, 7726, 928, 7727, 931,
  7728, 934, 7729, 936, 7730, 938, 7731, 940,
  7732, 942, 7733, 944, 7734, 946, 7735, 948,
  7736, 950, 7737, 953, 7738, 956, 7739, 958,
  7740, 960, 7741, 962, 7742, 964, 7743, 966,
  7744, 968, 7745, 970, 7746, 972, 7747, 974,
  7748, 976, 7749, 978, 7750, 980, 7751, 982,
  7752, 984, 7753, 986, 7754, 988, 7755, 990,
  7756, 992, 7757, 995, 7758, 998, 7759, 1001,
  7760, 1004, 7761, 1007, 7762, 1010, 7763, 1013,
  7764, 1016, 7765, 1018, 7766, 1020, 7767, 1022,
  7768, 1024, 7769, 1026, 7770, 1028, 7771, 1030,
  7772, 1032, 7773, 1035, 7774, 1038, 7775, 1040,
  7776, 1042, 7777, 1044, 7778, 1046, 7779, 1048,
  7780, 1050, 7781, 1053, 7782, 1056, 7783, 1059,
  7784, 1062, 7785, 1065, 7786, 1068, 7787, 1070,
  7788, 1072, 7789, 1074, 7790, 1076, 7791, 1078,
  7792, 1080, 7793, 1082, 7794, 1084, 7795, 1086,
  7796, 1088, 7797, 1090, 7798, 1092, 7799, 1094,
  7800, 1096, 7801, 1099, 7802, 1102, 7803, 1105,
  7804, 1108, 7805, 1110, 7806, 1112, 7807, 1114,
  7808, 1116, 7809, 1118, 7810, 1120, 7811, 1122,
  7812, 1124, 7813, 1126, 7814, 1128, 7815, 1130,
  7816, 1132, 7817, 1134, 7818, 1136, 7819, 1138,
  7820, 1140, 7821, 1142, 7822, 1144, 7823, 1146,
  7824, 1148, 7825, 1150, 7826, 1152, 7827, 1154,
  7828, 1156, 7829, 1158, 7830, 1160, 7831, 1162,
  7832, 1164, 7833, 1166, 7835, 1168, 7840, 1170,
  7841, 1172, 7842, 1174, 7843, 1176, 7844, 1178,
  7845, 1181, 7846, 1184, 7847, 1187, 7848, 1190,
  7849, 1193, 7850, 1196, 7851, 1199, 7852, 1202,
  7853, 1205, 7854, 1208, 7855, 1211, 7856, 1214,
  7857, 1217, 7858, 1220, 7859, 1223, 7860, 1226,
  7861, 1229, 7862, 1232, 7863, 1235, 7864, 1238,
  7865, 1240, 7866, 1242, 7867, 1244, 7868, 1246,
  7869, 1248, 7870, 1250, 7871, 1253, 7872, 1256,
  7873, 1259, 7874, 1262, 7875, 1265, 7876, 1268,
  7877, 1271, 7878, 1274, 7879, 1277, 7880, 1280,
  7881, 1282, 7882, 1284, 7883, 1286, 7884, 1288,
  7885, 1290, 7886, 1292, 7887, 1294, 7888, 1296,
  7889, 1299, 7890, 1302, 7891, 1305, 7892, 1308,
  7893, 1311, 7894, 1314, 7895, 1317, 7896, 1320,
  7897, 1323, 7898, 1326, 7899, 1329, 7900, 1332,
  7901, 1335, 7902, 1338, 7903, 1341, 7904, 1344,
  7905, 1347, 7906, 1350, 7907, 1353, 7908, 1356,
  7909, 1358, 7910, 1360, 7911, 1362, 7912, 1364,
  7913, 1367, 7914, 1370, 7915, 1373, 7916, 1376,
  7917, 1379, 7918, 1382, 7919, 1385, 7920, 1388,
  7921, 1391, 7922, 1394, 7923, 1396, 7924, 1398,
  7925, 1400, 7926, 1402, 7927, 1404, 7928, 1406,
  7929, 1408, 7936, 1410, 7937, 1412, 7938, 1414,
  7939, 1417, 7940, 1420, 7941, 1423, 7942, 1426,
  7943, 1429, 7944, 1432, 7945, 1434, 7946, 1436,
  7947, 1439, 7948, 1442, 7949, 1445, 7950, 1448,
  7951, 1451, 7952, 1454, 7953, 1456, 7954, 1458,
  7955, 1461, 7956, 1464, 7957, 1467, 7960, 1470,
  7961, 1472, 7962, 1474, 7963, 1477, 7964, 1480,
  7965, 1483, 7968, 1486, 7969, 1488, 7970, 1490,
  7971, 1493, 7972, 1496, 7973, 1499, 7974, 1502,
  7975, 1505, 7976, 1508, 7977, 1510, 7978, 1512,
  7979, 1515, 7980, 1518, 7981, 1521, 7982, 1524,
  7983, 1527, 7984, 1530, 7985, 1532, 7986, 1534,
  7987, 1537, 7988, 1540, 7989, 1543, 7990, 1546,
  7991, 1549, 7992, 1552, 7993, 1554, 7994, 1556,
  7995, 1559, 7996, 1562, 7997, 1565, 7998, 1568,
  7999, 1571, 8000, 1574, 8001, 1576, 8002, 1578,
  8003, 1581, 8004, 1584, 8005, 1587, 8008, 1590,
  8009, 1592, 8010, 1594, 8011, 1597, 8012, 1600,
  8013, 1603, 8016, 1606, 8017, 1608, 8018, 1610,
  8019, 1613, 8020, 1616, 8021, 1619, 8022, 1622,
  8023, 1625, 8025, 1628, 8027, 1630, 8029, 1633,
  8031, 1636, 8032, 1639, 8033, 1641, 8034, 1643,
  8035, 1646, 8036, 1649, 8037, 1652, 8038, 1655,
  8039, 1658, 8040, 1661, 8041, 1663, 8042, 1665,
  8043, 1668, 8044, 1671, 8045, 1674, 8046, 1677,
  8047, 1680, 8048, 1683, 8049, 1685, 8050, 1687,
  8051, 1689, 8052, 1691, 8053, 1693, 8054, 1695,
  8055, 1697, 8056, 1699, 8057, 1701, 8058, 1703,
  8059, 1705, 8060, 1707, 8061, 1709, 8064, 1711,
  8065, 1714, 8066, 1717, 8067, 1721, 8068, 1725,
  8069, 1729, 8070, 1733, 8071, 1737, 8072, 1741,
  8073, 1744, 8074, 1747, 8075, 1751, 8076, 1755,
  8077, 1759, 8078, 1763, 8079, 1767, 8080, 1771,
  8081, 1774, 8082, 1777, 8083, 1781, 8084, 1785,
  8085, 1789, 8086, 1793, 8087, 1797, 8088, 1801,
  8089, 1804, 8090, 1807, 8091, 1811, 8092, 1815,
  8093, 1819, 8094, 1823, 8095, 1827, 8096, 1831,
  8097, 1834, 8098, 1837, 8099, 1841, 8100, 1845,
  8101, 1849, 8102, 1853, 8103, 1857, 8104, 1861,
  8105, 1864, 8106, 1867, 8107, 1871, 8108, 1875,
  8109, 1879, 8110, 1883, 8111, 1887, 8112, 1891,
  8113, 1893, 8114, 1895, 8115, 1898, 8116, 1900,
  8118, 1903, 8119, 1905, 8120, 1908, 8121, 1910,
  8122, 1912, 8123, 1914, 8124, 1916, 8126, 1918,
  8129, 1919, 8130, 1921, 8131, 1924, 8132, 1926,
  8134, 1929, 8135, 1931, 8136, 1934, 8137, 1936,
  8138, 1938, 8139, 1940, 8140, 1942, 8141, 1944,
  8142, 1946, 8143, 1948, 8144, 1950, 8145, 1952,
  8146, 1954, 8147, 1957, 8150, 1960, 8151, 1962,
  8152, 1965, 8153, 1967, 8154, 1969, 8155, 1971,
  8157, 1973, 8158, 1975, 8159, 1977, 8160, 1979,
  8161, 1981, 8162, 1983, 8163, 1986, 8164, 1989,
  8165, 1991, 8166, 1993, 8167, 1995, 8168, 1998,
  8169, 2000, 8170, 2002, 8171, 2004, 8172, 2006,
  8173, 2008, 8174, 2010, 8175, 2012, 8178, 2013,
  8179, 2016, 8180, 2018, 8182, 2021, 8183, 2023,
  8184, 2026, 8185, 2028, 8186, 2030, 8187, 2032,
  8188, 2034, 8189, 2036, 8192, 2037, 8193, 2038,
  8486, 2039, 8490, 2040, 8491, 2041, 8602, 2043,
  8603, 2045, 8622, 2047, 8653, 2049, 8654, 2051,
  8655, 2053, 8708, 2055, 8713, 2057, 8716, 2059,
  8740, 2061, 8742, 2063, 8769, 2065, 8772, 2067,
  8775, 2069, 8777, 2071, 8800, 2073, 8802, 2075,
  8813, 2077, 8814, 2079, 8815, 2081, 8816, 2083,
  8817, 2085, 8820, 2087, 8821, 2089, 8824, 2091,
  8825, 2093, 8832, 2095, 8833, 2097, 8836, 2099,
  8837, 2101, 8840, 2103, 8841, 2105, 8876, 2107,
  8877, 2109, 8878, 2111, 8879, 2113, 8928, 2115,
  8929, 2117, 8930, 2119, 8931, 2121, 8938, 2123,
  8939, 2125, 8940, 2127, 8941, 2129, 9001, 2131,
  9002, 2132, 10972, 2133, 12364, 2135, 12366, 2137,
  12368, 2139, 12370, 2141, 12372, 2143, 12374, 2145,
  12376, 2147, 12378, 2149, 12380, 2151, 12382, 2153,
  12384, 2155, 12386, 2157, 12389, 2159, 12391, 2161,
  12393, 2163, 12400, 2165, 12401, 2167, 12403, 2169,
  12404, 2171, 12406, 2173, 12407, 2175, 12409, 2177,
  12410, 2179, 12412, 2181, 12413, 2183, 12436, 2185,
  12446, 2187, 12460, 2189, 12462, 2191, 12464, 2193,
  12466, 2195, 12468, 2197, 12470, 2199, 12472, 2201,
  12474, 2203, 12476, 2205, 12478, 2207, 12480, 2209,
  12482, 2211, 12485, 2213, 12487, 2215, 12489, 2217,
  12496, 2219, 12497, 2221, 12499, 2223, 12500, 2225,
  12502, 2227, 12503, 2229, 12505, 2231, 12506, 2233,
  12508, 2235, 12509, 2237, 12532, 2239, 12535, 2241,
  12536, 2243, 12537, 2245, 12538, 2247, 12542, 2249,
  63746, 2251, 63747, 2252, 63748, 2253, 63749, 2254,
  63750, 2255, 63751, 2256, 63752, 2257, 63753, 2258,
  63754, 2259, 63755, 2260, 63756, 2261, 63757, 2262,
  63758, 2263, 63759, 2264, 63760, 2265, 63761, 2266,
  63762, 2267, 63763, 2268, 63764, 2269, 63765, 2270,
  63766, 2271, 63767, 2272, 63768, 2273, 63769, 2274,
  63770, 2275, 63771, 2276, 63772, 2277, 63773, 2278,
  63774, 2279, 63775, 2280, 63776, 2281, 63777, 2282,
  63778, 2283, 63779, 2284, 63780, 2285, 63781, 2286,
  63782, 2287, 63783, 2288, 63784, 2289, 63785, 2290,
  63786, 2291, 63787, 2292, 63788, 2293, 63789, 2294,
  63790, 2295, 63791, 2296, 63792, 2297, 63793, 2298,
  63794, 2299, 63795, 2300, 63796, 2301, 63797, 2302,
  63798, 2303, 63799, 2304, 63800, 2305, 63801, 2306,
  63802, 2307, 63803, 2308, 63804, 2309, 63805, 2310,
  63806, 2311, 63807, 2312, 63808, 2313, 63809, 2314,
  63810, 2315, 63811, 2316, 63812, 2317, 63813, 2318,
  63814, 2319, 63815, 2320, 63816, 2321, 63817, 2322,
  63818, 2323, 63819, 2324, 63820, 2325, 63821, 2326,
  63822, 2327, 63823, 2328, 63824, 2329, 63825, 2330,
  63826, 2331, 63827, 2332, 63828, 2333, 63829, 2334,
  63830, 2335, 63831, 2336, 63832, 2337, 63833, 2338,
  63834, 2339, 63835, 2340, 63836, 2341, 63837, 2342,
  63838, 2343, 63839, 2344, 63840, 2345, 63841, 2346,
  63842, 2347, 63843, 2348, 63844, 2349, 63845, 2350,
  63846, 2351, 63847, 2352, 63848, 2353, 63849, 2354,
  63850, 2355, 63851, 2356, 63852, 2357, 63853, 2358,
  63854, 2359, 63855, 2360, 63856, 2361, 63857, 2362,
  63858, 2363, 63859, 2364, 63860, 2365, 63861, 2366,
  63862, 2367, 63863, 2368, 63864, 2369, 63865, 2370,
  63866, 2371, 63867, 2372, 63868, 2373, 63869, 2374,
  63870, 2375, 63871, 2376, 63872, 2377, 63873, 2378,
  63874, 2379, 63875, 2380, 63876, 2381, 63877, 2382,
  63878, 2383, 63879, 2384, 63880, 2385, 63881, 2386,
  63882, 2387, 63883, 2388, 63884, 2389, 63885, 2390,
  63886, 2391, 63887, 2392, 63888, 2393, 63889, 2394,
  63890, 2395, 63891, 2396, 63892, 2397, 63893, 2398,
  63894, 2399, 63895, 2400, 63896, 2401, 63897, 2402,
  63898, 2403, 63899, 2404, 63900, 2405, 63901, 2406,
  63902, 2407, 63903, 2408, 63904, 2409, 63905, 2410,
  63906, 2411, 63907, 2412, 63908, 2413, 63909, 2414,
  63910, 2415, 63911, 2416, 63912, 2417, 63913, 2418,
  63914, 2419, 63915, 2420, 63916, 2421, 63917, 2422,
  63918, 2423, 63919, 2424, 63920, 2425, 63921, 2426,
  63922, 2427, 63923, 2428, 63924, 2429, 63925, 2430,
  63926, 2431, 63927, 2432, 63928, 2433, 63929, 2434,
  63930, 2435, 63931, 2436, 63932, 2437, 63933, 2438,
  63934, 2439, 63935, 2440, 63936, 2441, 63937, 2442,
  63938, 2443, 63939, 2444, 63940, 2445, 63941, 2446,
  63942, 2447, 63943, 2448, 63944, 2449, 63945, 2450,
  63946, 2451, 63947, 2452, 63948, 2453, 63949, 2454,
  63950, 2455, 63951, 2456, 63952, 2457, 63953, 2458,
  63954, 2459, 63955, 2460, 63956, 2461, 63957, 2462,
  63958, 2463, 63959, 2464, 63960, 2465, 63961, 2466,
  63962, 2467, 63963, 2468, 63964, 2469, 63965, 2470,
  63966, 2471, 63967, 2472, 63968, 2473, 63969, 2474,
  63970, 2475, 63971, 2476, 63972, 2477, 63973, 2478,
  63974, 2479, 63975, 2480, 63976, 2481, 63977, 2482,
  63978, 2483, 63979, 2484, 63980, 2485, 63981, 2486,
  63982, 2487, 63983, 2488, 63984, 2489, 63985, 2490,
  63986, 2491, 63987, 2492, 63988, 2493, 63989, 2494,
  63990, 2495, 63991, 2496, 63992, 2497, 63993, 2498,
  63994, 2499, 63995, 2500, 63996, 2501, 63997, 2502,
  63998, 2503, 63999, 2504, 64000, 2505, 64001, 2506,
  64002, 2507, 64003, 2508, 64004, 2509, 64005, 2510,
  64006, 2511, 64007, 2512, 64008, 2513, 64009, 2514,
  64010, 2515, 64011, 2516, 64012, 2517, 64013, 2518,
  64016, 2519, 64018, 2520, 64021, 2521, 64022, 2522,
  64023, 2523, 64024, 2524, 64025, 2525, 64026, 2526,
  64027, 2527, 64028, 2528, 64029, 2529, 64030, 2530,
  64032, 2531, 64034, 2532, 64037, 2533, 64038, 2534,
  64042, 2535, 64043, 2536, 64044, 2537, 64045, 2538,
  64048, 2539, 64049, 2540, 64050, 2541, 64051, 2542,
  64052, 2543, 64053, 2544, 64054, 2545, 64055, 2546,
  64056, 2547, 64057, 2548, 64058, 2549, 64059, 2550,
  64060, 2551, 64061, 2552, 64062, 2553, 64063, 2554,
  64064, 2555, 64065, 2556, 64066, 2557, 64067, 2558,
  64068, 2559, 64069, 2560, 64070, 2561, 64071, 2562,
  64072, 2563, 64073, 2564, 64074, 2565, 64075, 2566,
  64076, 2567, 64077, 2568, 64078, 2569, 64079, 2570,
  64080, 2571, 64081, 2572, 64082, 2573, 64083, 2574,
  64084, 2575, 64085, 2576, 64086, 2577, 64087, 2578,
  64088, 2579, 64089, 2580, 64090, 2581, 64091, 2582,
  64092, 2583, 64093, 2584, 64094, 2585, 64095, 2586,
  64096, 2587, 64097, 2588, 64098, 2589, 64099, 2590,
  64100, 2591, 64101, 2592, 64102, 2593, 64103, 2594,
  64104, 2595, 64105, 2596, 64106, 2597, 64285, 2598,
  64287, 2600, 64298, 2602, 64299, 2604, 64300, 2606,
  64301, 2609, 64302, 2612, 64303, 2614, 64304, 2616,
  64305, 2618, 64306, 2620, 64307, 2622, 64308, 2624,
  64309, 2626, 64310, 2628, 64312, 2630, 64313, 2632,
  64314, 2634, 64315, 2636, 64316, 2638, 64318, 2640,
  64320, 2642, 64321, 2644, 64323, 2646, 64324, 2648,
  64326, 2650, 64327, 2652, 64328, 2654, 64329, 2656,
  64330, 2658, 64331, 2660, 64332, 2662, 64333, 2664,
  64334, 2666, 119134, 2668, 119135, 2670, 119136, 2672,
  119137, 2675, 119138, 2678, 119139, 2681, 119140, 2684,
  119227, 2687, 119228, 2689, 119229, 2691, 119230, 2694,
  119231, 2697, 119232, 2700, 194560, 2703, 194561, 2704,
  194562, 2705, 194563, 2706, 194564, 2707, 194565, 2708,
  194566, 2709, 194567, 2710, 194568, 2711, 194569, 2712,
  194570, 2713, 194571, 2714, 194572, 2715, 194573, 2716,
  194574, 2717, 194575, 2718, 194576, 2719, 194577, 2720,
  194578, 2721, 194579, 2722, 194580, 2723, 194581, 2724,
  194582, 2725, 194583, 2726, 194584, 2727, 194585, 2728,
  194586, 2729, 194587, 2730, 194588, 2731, 194589, 2732,
  194590, 2733, 194591, 2734, 194592, 2735, 194593, 2736,
  194594, 2737, 194595, 2738, 194596, 2739, 194597, 2740,
  194598, 2741, 194599, 2742, 194600, 2743, 194601, 2744,
  194602, 2745, 194603, 2746, 194604, 2747, 194605, 2748,
  194606, 2749, 194607, 2750, 194608, 2751, 194609, 2752,
  194610, 2753, 194611, 2754, 194612, 2755, 194613, 2756,
  194614, 2757, 194615, 2758, 194616, 2759, 194617, 2760,
  194618, 2761, 194619, 2762, 194620, 2763, 194621, 2764,
  194622, 2765, 194623, 2766, 194624, 2767, 194625, 2768,
  194626, 2769, 194627, 2770, 194628, 2771, 194629, 2772,
  194630, 2773, 194631, 2774, 194632, 2775, 194633, 2776,
  194634, 2777, 194635, 2778, 194636, 2779, 194637, 2780,
  194638, 2781, 194639, 2782, 194640, 2783, 194641, 2784,
  194642, 2785, 194643, 2786, 194644, 2787, 194645, 2788,
  194646, 2789, 194647, 2790, 194648, 2791, 194649, 2792,
  194650, 2793, 194651, 2794, 194652, 2795, 194653, 2796,
  194654, 2797, 194655, 2798, 194656, 2799, 194657, 2800,
  194658, 2801, 194659, 2802, 194660, 2803, 194661, 2804,
  194662, 2805, 194663, 2806, 194664, 2807, 194665, 2808,
  194666, 2809, 194667, 2810, 194668, 2811, 194669, 2812,
  194670, 2813, 194671, 2814, 194672, 2815, 194673, 2816,
  194674, 2817, 194675, 2818, 194676, 2819, 194677, 2820,
  194678, 2821, 194679, 2822, 194680, 2823, 194681, 2824,
  194682, 2825, 194683, 2826, 194684, 2827, 194685, 2828,
  194686, 2829, 194687, 2830, 194688, 2831, 194689, 2832,
  194690, 2833, 194691, 2834, 194692, 2835, 194693, 2836,
  194694, 2837, 194695, 2838, 194696, 2839, 194697, 2840,
  194698, 2841, 194699, 2842, 194700, 2843, 194701, 2844,
  194702, 2845, 194703, 2846, 194704, 2847, 194705, 2848,
  194706, 2849, 194707, 2850, 194708, 2851, 194709, 2852,
  194710, 2853, 194711, 2854, 194712, 2855, 194713, 2856,
  194714, 2857, 194715, 2858, 194716, 2859, 194717, 2860,
  194718, 2861, 194719, 2862, 194720, 2863, 194721, 2864,
  194722, 2865, 194723, 2866, 194724, 2867, 194725, 2868,
  194726, 2869, 194727, 2870, 194728, 2871, 194729, 2872,
  194730, 2873, 194731, 2874, 194732, 2875, 194733, 2876,
  194734, 2877, 194735, 2878, 194736, 2879, 194737, 2880,
  194738, 2881, 194739, 2882, 194740, 2883, 194741, 2884,
  194742, 2885, 194743, 2886, 194744, 2887, 194745, 2888,
  194746, 2889, 194747, 2890, 194748, 2891, 194749, 2892,
  194750, 2893, 194751, 2894, 194752, 2895, 194753, 2896,
  194754, 2897, 194755, 2898, 194756, 2899, 194757, 2900,
  194758, 2901, 194759, 2902, 194760, 2903, 194761, 2904,
  194762, 2905, 194763, 2906, 194764, 2907, 194765, 2908,
  194766, 2909, 194767, 2910, 194768, 2911, 194769, 2912,
  194770, 2913, 194771, 2914, 194772, 2915, 194773, 2916,
  194774, 2917, 194775, 2918, 194776, 2919, 194777, 2920,
  194778, 2921, 194779, 2922, 194780, 2923, 194781, 2924,
  194782, 2925, 194783, 2926, 194784, 2927, 194785, 2928,
  194786, 2929, 194787, 2930, 194788, 2931, 194789, 2932,
  194790, 2933, 194791, 2934, 194792, 2935, 194793, 2936,
  194794, 2937, 194795, 2938, 194796, 2939, 194797, 2940,
  194798, 2941, 194799, 2942, 194800, 2943, 194801, 2944,
  194802, 2945, 194803, 2946, 194804, 2947, 194805, 2948,
  194806, 2949, 194807, 2950, 194808, 2951, 194809, 2952,
  194810, 2953, 194811, 2954, 194812, 2955, 194813, 2956,
  194814, 2957, 194815, 2958, 194816, 2959, 194817, 2960,
  194818, 2961, 194819, 2962, 194820, 2963, 194821, 2964,
  194822, 2965, 194823, 2966, 194824, 2967, 194825, 2968,
  194826, 2969, 194827, 2970, 194828, 2971, 194829, 2972,
  194830, 2973, 194831, 2974, 194832, 2975, 194833, 2976,
  194834, 2977, 194835, 2978, 194836, 2979, 194837, 2980,
  194838, 2981, 194839, 2982, 194840, 2983, 194841, 2984,
  194842, 2985, 194843, 2986, 194844, 2987, 194845, 2988,
  194846, 2989, 194847, 2990, 194848, 2991, 194849, 2992,
  194850, 2993, 194851, 2994, 194852, 2995, 194853, 2996,
  194854, 2997, 194855, 2998, 194856, 2999, 194857, 3000,
  194858, 3001, 194859, 3002, 194860, 3003, 194861, 3004,
  194862, 3005, 194863, 3006, 194864, 3007, 194865, 3008,
  194866, 3009, 194867, 3010, 194868, 3011, 194869, 3012,
  194870, 3013, 194871, 3014, 194872, 3015, 194873, 3016,
  194874, 3017, 194875, 3018, 194876, 3019, 194877, 3020,
  194878, 3021, 194879, 3022, 194880, 3023, 194881, 3024,
  194882, 3025, 194883, 3026, 194884, 3027, 194885, 3028,
  194886, 3029, 194887, 3030, 194888, 3031, 194889, 3032,
  194890, 3033, 194891, 3034, 194892, 3035, 194893, 3036,
  194894, 3037, 194895, 3038, 194896, 3039, 194897, 3040,
  194898, 3041, 194899, 3042, 194900, 3043, 194901, 3044,
  194902, 3045, 194903, 3046, 194904, 3047, 194905, 3048,
  194906, 3049, 194907, 3050, 194908, 3051, 194909, 3052,
  194910, 3053, 194911, 3054, 194912, 3055, 194913, 3056,
  194914, 3057, 194915, 3058, 194916, 3059, 194917, 3060,
  194918, 3061, 194919, 3062, 194920, 3063, 194921, 3064,
  194922, 3065, 194923, 3066, 194924, 3067, 194925, 3068,
  194926, 3069, 194927, 3070, 194928, 3071, 194929, 3072,
  194930, 3073, 194931, 3074, 194932, 3075, 194933, 3076,
  194934, 3077, 194935, 3078, 194936, 3079, 194937, 3080,
  194938, 3081, 194939, 3082, 194940, 3083, 194941, 3084,
  194942, 3085, 194943, 3086, 194944, 3087, 194945, 3088,
  194946, 3089, 194947, 3090, 194948, 3091, 194949, 3092,
  194950, 3093, 194951, 3094, 194952, 3095, 194953, 3096,
  194954, 3097, 194955, 3098, 194956, 3099, 194957, 3100,
  194958, 3101, 194959, 3102, 194960, 3103, 194961, 3104,
  194962, 3105, 194963, 3106, 194964, 3107, 194965, 3108,
  194966, 3109, 194967, 3110, 194968, 3111, 194969, 3112,
  194970, 3113, 194971, 3114, 194972, 3115, 194973, 3116,
  194974, 3117, 194975, 3118, 194976, 3119, 194977, 3120,
  194978, 3121, 194979, 3122, 194980, 3123, 194981, 3124,
  194982, 3125, 194983, 3126, 194984, 3127, 194985, 3128,
  194986, 3129, 194987, 3130, 194988, 3131, 194989, 3132,
  194990, 3133, 194991, 3134, 194992, 3135, 194993, 3136,
  194994, 3137, 194995, 3138, 194996, 3139, 194997, 3140,
  194998, 3141, 194999, 3142, 195000, 3143, 195001, 3144,
  195002, 3145, 195003, 3146, 195004, 3147, 195005, 3148,
  195006, 3149, 195007, 3150, 195008, 3151, 195009, 3152,
  195010, 3153, 195011, 3154, 195012, 3155, 195013, 3156,
  195014, 3157, 195015, 3158, 195016, 3159, 195017, 3160,
  195018, 3161, 195019, 3162, 195020, 3163, 195021, 3164,
  195022, 3165, 195023, 3166, 195024, 3167, 195025, 3168,
  195026, 3169, 195027, 3170, 195028, 3171, 195029, 3172,
  195030, 3173, 195031, 3174, 195032, 3175, 195033, 3176,
  195034, 3177, 195035, 3178, 195036, 3179, 195037, 3180,
  195038, 3181, 195039, 3182, 195040, 3183, 195041, 3184,
  195042, 3185, 195043, 3186, 195044, 3187, 195045, 3188,
  195046, 3189, 195047, 3190, 195048, 3191, 195049, 3192,
  195050, 3193, 195051, 3194, 195052, 3195, 195053, 3196,
  195054, 3197, 195055, 3198, 195056, 3199, 195057, 3200,
  195058, 3201, 195059, 3202, 195060, 3203, 195061, 3204,
  195062, 3205, 195063, 3206, 195064, 3207, 195065, 3208,
  195066, 3209, 195067, 3210, 195068, 3211, 195069, 3212,
  195070, 3213, 195071, 3214, 195072, 3215, 195073, 3216,
  195074, 3217, 195075, 3218, 195076, 3219, 195077, 3220,
  195078, 3221, 195079, 3222, 195080, 3223, 195081, 3224,
  195082, 3225, 195083, 3226, 195084, 3227, 195085, 3228,
  195086, 3229, 195087, 3230, 195088, 3231, 195089, 3232,
  195090, 3233, 195091, 3234, 195092, 3235, 195093, 3236,
  195094, 3237, 195095, 3238, 195096, 3239, 195097, 3240,
  195098, 3241, 195099, 3242, 195100, 3243, 195101, 3244,
  3245
};

c_global static const krb5_ui_4 _ucdcmp_decomp[3245] = {
  65, 768, 65, 769, 65, 770, 65, 771,
  65, 776, 65, 778, 67, 807, 69, 768,
  69, 769, 69, 770, 69, 776, 73, 768,
  73, 769, 73, 770, 73, 776, 78, 771,
  79, 768, 79, 769, 79, 770, 79, 771,
  79, 776, 85, 768, 85, 769, 85, 770,
  85, 776, 89, 769, 97, 768, 97, 769,
  97, 770, 97, 771, 97, 776, 97, 778,
  99, 807, 101, 768, 101, 769, 101, 770,
  101, 776, 105, 768, 105, 769, 105, 770,
  105, 776, 110, 771, 111, 768, 111, 769,
  111, 770, 111, 771, 111, 776, 117, 768,
  117, 769, 117, 770, 117, 776, 121, 769,
  121, 776, 65, 772, 97, 772, 65, 774,
  97, 774, 65, 808, 97, 808, 67, 769,
  99, 769, 67, 770, 99, 770, 67, 775,
  99, 775, 67, 780, 99, 780, 68, 780,
  100, 780, 69, 772, 101, 772, 69, 774,
  101, 774, 69, 775, 101, 775, 69, 808,
  101, 808, 69, 780, 101, 780, 71, 770,
  103, 770, 71, 774, 103, 774, 71, 775,
  103, 775, 71, 807, 103, 807, 72, 770,
  104, 770, 73, 771, 105, 771, 73, 772,
  105, 772, 73, 774, 105, 774, 73, 808,
  105, 808, 73, 775, 74, 770, 106, 770,
  75, 807, 107, 807, 76, 769, 108, 769,
  76, 807, 108, 807, 76, 780, 108, 780,
  78, 769, 110, 769, 78, 807, 110, 807,
  78, 780, 110, 780, 79, 772, 111, 772,
  79, 774, 111, 774, 79, 779, 111, 779,
  82, 769, 114, 769, 82, 807, 114, 807,
  82, 780, 114, 780, 83, 769, 115, 769,
  83, 770, 115, 770, 83, 807, 115, 807,
  83, 780, 115, 780, 84, 807, 116, 807,
  84, 780, 116, 780, 85, 771, 117, 771,
  85, 772, 117, 772, 85, 774, 117, 774,
  85, 778, 117, 778, 85, 779, 117, 779,
  85, 808, 117, 808, 87, 770, 119, 770,
  89, 770, 121, 770, 89, 776, 90, 769,
  122, 769, 90, 775, 122, 775, 90, 780,
  122, 780, 79, 795, 111, 795, 85, 795,
  117, 795, 65, 780, 97, 780, 73, 780,
  105, 780, 79, 780, 111, 780, 85, 780,
  117, 780, 85, 776, 772, 117, 776, 772,
  85, 776, 769, 117, 776, 769, 85, 776,
  780, 117, 776, 780, 85, 776, 768, 117,
  776, 768, 65, 776, 772, 97, 776, 772,
  65, 775, 772, 97, 775, 772, 198, 772,
  230, 772, 71, 780, 103, 780, 75, 780,
  107, 780, 79, 808, 111, 808, 79, 808,
  772, 111, 808, 772, 439, 780, 658, 780,
  106, 780, 71, 769, 103, 769, 78, 768,
  110, 768, 65, 778, 769, 97, 778, 769,
  198, 769, 230, 769, 216, 769, 248, 769,
  65, 783, 97, 783, 65, 785, 97, 785,
  69, 783, 101, 783, 69, 785, 101, 785,
  73, 783, 105, 783, 73, 785, 105, 785,
  79, 783, 111, 783, 79, 785, 111, 785,
  82, 783, 114, 783, 82, 785, 114, 785,
  85, 783, 117, 783, 85, 785, 117, 785,
  83, 806, 115, 806, 84, 806, 116, 806,
  72, 780, 104, 780, 65, 775, 97, 775,
  69, 807, 101, 807, 79, 776, 772, 111,
  776, 772, 79, 771, 772, 111, 771, 772,
  79, 775, 111, 775, 79, 775, 772, 111,
  775, 772, 89, 772, 121, 772, 768, 769,
  787, 776, 769, 697, 59, 168, 769, 913,
  769, 183, 917, 769, 919, 769, 921, 769,
  927, 769, 933, 769, 937, 769, 953, 776,
  769, 921, 776, 933, 776, 945, 769, 949,
  769, 951, 769, 953, 769, 965, 776, 769,
  953, 776, 965, 776, 959, 769, 965, 769,
  969, 769, 978, 769, 978, 776, 1045, 768,
  1045, 776, 1043, 769, 1030, 776, 1050, 769,
  1048, 768, 1059, 774, 1048, 774, 1080, 774,
  1077, 768, 1077, 776, 1075, 769, 1110, 776,
  1082, 769, 1080, 768, 1091, 774, 1140, 783,
  1141, 783, 1046, 774, 1078, 774, 1040, 774,
  1072, 774, 1040, 776, 1072, 776, 1045, 774,
  1077, 774, 1240, 776, 1241, 776, 1046, 776,
  1078, 776, 1047, 776, 1079, 776, 1048, 772,
  1080, 772, 1048, 776, 1080, 776, 1054, 776,
  1086, 776, 1256, 776, 1257, 776, 1069, 776,
  1101, 776, 1059, 772, 1091, 772, 1059, 776,
  1091, 776, 1059, 779, 1091, 779, 1063, 776,
  1095, 776, 1067, 776, 1099, 776, 1575, 1619,
  1575, 1620, 1608, 1620, 1575, 1621, 1610, 1620,
  1749, 1620, 1729, 1620, 1746, 1620, 2344, 2364,
  2352, 2364, 2355, 2364, 2325, 2364, 2326, 2364,
  2327, 2364, 2332, 2364, 2337, 2364, 2338, 2364,
  2347, 2364, 2351, 2364, 2503, 2494, 2503, 2519,
  2465, 2492, 2466, 2492, 2479, 2492, 2610, 2620,
  2616, 2620, 2582, 2620, 2583, 2620, 2588, 2620,
  2603, 2620, 2887, 2902, 2887, 2878, 2887, 2903,
  2849, 2876, 2850, 2876, 2962, 3031, 3014, 3006,
  3015, 3006, 3014, 3031, 3142, 3158, 3263, 3285,
  3270, 3285, 3270, 3286, 3270, 3266, 3270, 3266,
  3285, 3398, 3390, 3399, 3390, 3398, 3415, 3545,
  3530, 3545, 3535, 3545, 3535, 3530, 3545, 3551,
  3906, 4023, 3916, 4023, 3921, 4023, 3926, 4023,
  3931, 4023, 3904, 4021, 3953, 3954, 3953, 3956,
  4018, 3968, 4019, 3968, 3953, 3968, 3986, 4023,
  3996, 4023, 4001, 4023, 4006, 4023, 4011, 4023,
  3984, 4021, 4133, 4142, 65, 805, 97, 805,
  66, 775, 98, 775, 66, 803, 98, 803,
  66, 817, 98, 817, 67, 807, 769, 99,
  807, 769, 68, 775, 100, 775, 68, 803,
  100, 803, 68, 817, 100, 817, 68, 807,
  100, 807, 68, 813, 100, 813, 69, 772,
  768, 101, 772, 768, 69, 772, 769, 101,
  772, 769, 69, 813, 101, 813, 69, 816,
  101, 816, 69, 807, 774, 101, 807, 774,
  70, 775, 102, 775, 71, 772, 103, 772,
  72, 775, 104, 775, 72, 803, 104, 803,
  72, 776, 104, 776, 72, 807, 104, 807,
  72, 814, 104, 814, 73, 816, 105, 816,
  73, 776, 769, 105, 776, 769, 75, 769,
  107, 769, 75, 803, 107, 803, 75, 817,
  107, 817, 76, 803, 108, 803, 76, 803,
  772, 108, 803, 772, 76, 817, 108, 817,
  76, 813, 108, 813, 77, 769, 109, 769,
  77, 775, 109, 775, 77, 803, 109, 803,
  78, 775, 110, 775, 78, 803, 110, 803,
  78, 817, 110, 817, 78, 813, 110, 813,
  79, 771, 769, 111, 771, 769, 79, 771,
  776, 111, 771, 776, 79, 772, 768, 111,
  772, 768, 79, 772, 769, 111, 772, 769,
  80, 769, 112, 769, 80, 775, 112, 775,
  82, 775, 114, 775, 82, 803, 114, 803,
  82, 803, 772, 114, 803, 772, 82, 817,
  114, 817, 83, 775, 115, 775, 83, 803,
  115, 803, 83, 769, 775, 115, 769, 775,
  83, 780, 775, 115, 780, 775, 83, 803,
  775, 115, 803, 775, 84, 775, 116, 775,
  84, 803, 116, 803, 84, 817, 116, 817,
  84, 813, 116, 813, 85, 804, 117, 804,
  85, 816, 117, 816, 85, 813, 117, 813,
  85, 771, 769, 117, 771, 769, 85, 772,
  776, 117, 772, 776, 86, 771, 118, 771,
  86, 803, 118, 803, 87, 768, 119, 768,
  87, 769, 119, 769, 87, 776, 119, 776,
  87, 775, 119, 775, 87, 803, 119, 803,
  88, 775, 120, 775, 88, 776, 120, 776,
  89, 775, 121, 775, 90, 770, 122, 770,
  90, 803, 122, 803, 90, 817, 122, 817,
  104, 817, 116, 776, 119, 778, 121, 778,
  383, 775, 65, 803, 97, 803, 65, 777,
  97, 777, 65, 770, 769, 97, 770, 769,
  65, 770, 768, 97, 770, 768, 65, 770,
  777, 97, 770, 777, 65, 770, 771, 97,
  770, 771, 65, 803, 770, 97, 803, 770,
  65, 774, 769, 97, 774, 769, 65, 774,
  768, 97, 774, 768, 65, 774, 777, 97,
  774, 777, 65, 774, 771, 97, 774, 771,
  65, 803, 774, 97, 803, 774, 69, 803,
  101, 803, 69, 777, 101, 777, 69, 771,
  101, 771, 69, 770, 769, 101, 770, 769,
  69, 770, 768, 101, 770, 768, 69, 770,
  777, 101, 770, 777, 69, 770, 771, 101,
  770, 771, 69, 803, 770, 101, 803, 770,
  73, 777, 105, 777, 73, 803, 105, 803,
  79, 803, 111, 803, 79, 777, 111, 777,
  79, 770, 769, 111, 770, 769, 79, 770,
  768, 111, 770, 768, 79, 770, 777, 111,
  770, 777, 79, 770, 771, 111, 770, 771,
  79, 803, 770, 111, 803, 770, 79, 795,
  769, 111, 795, 769, 79, 795, 768, 111,
  795, 768, 79, 795, 777, 111, 795, 777,
  79, 795, 771, 111, 795, 771, 79, 795,
  803, 111, 795, 803, 85, 803, 117, 803,
  85, 777, 117, 777, 85, 795, 769, 117,
  795, 769, 85, 795, 768, 117, 795, 768,
  85, 795, 777, 117, 795, 777, 85, 795,
  771, 117, 795, 771, 85, 795, 803, 117,
  795, 803, 89, 768, 121, 768, 89, 803,
  121, 803, 89, 777, 121, 777, 89, 771,
  121, 771, 945, 787, 945, 788, 945, 787,
  768, 945, 788, 768, 945, 787, 769, 945,
  788, 769, 945, 787, 834, 945, 788, 834,
  913, 787, 913, 788, 913, 787, 768, 913,
  788, 768, 913, 787, 769, 913, 788, 769,
  913, 787, 834, 913, 788, 834, 949, 787,
  949, 788, 949, 787, 768, 949, 788, 768,
  949, 787, 769, 949, 788, 769, 917, 787,
  917, 788, 917, 787, 768, 917, 788, 768,
  917, 787, 769, 917, 788, 769, 951, 787,
  951, 788, 951, 787, 768, 951, 788, 768,
  951, 787, 769, 951, 788, 769, 951, 787,
  834, 951, 788, 834, 919, 787, 919, 788,
  919, 787, 768, 919, 788, 768, 919, 787,
  769, 919, 788, 769, 919, 787, 834, 919,
  788, 834, 953, 787, 953, 788, 953, 787,
  768, 953, 788, 768, 953, 787, 769, 953,
  788, 769, 953, 787, 834, 953, 788, 834,
  921, 787, 921, 788, 921, 787, 768, 921,
  788, 768, 921, 787, 769, 921, 788, 769,
  921, 787, 834, 921, 788, 834, 959, 787,
  959, 788, 959, 787, 768, 959, 788, 768,
  959, 787, 769, 959, 788, 769, 927, 787,
  927, 788, 927, 787, 768, 927, 788, 768,
  927, 787, 769, 927, 788, 769, 965, 787,
  965, 788, 965, 787, 768, 965, 788, 768,
  965, 787, 769, 965, 788, 769, 965, 787,
  834, 965, 788, 834, 933, 788, 933, 788,
  768, 933, 788, 769, 933, 788, 834, 969,
  787, 969, 788, 969, 787, 768, 969, 788,
  768, 969, 787, 769, 969, 788, 769, 969,
  787, 834, 969, 788, 834, 937, 787, 937,
  788, 937, 787, 768, 937, 788, 768, 937,
  787, 769, 937, 788, 769, 937, 787, 834,
  937, 788, 834, 945, 768, 945, 769, 949,
  768, 949, 769, 951, 768, 951, 769, 953,
  768, 953, 769, 959, 768, 959, 769, 965,
  768, 965, 769, 969, 768, 969, 769, 945,
  787, 837, 945, 788, 837, 945, 787, 768,
  837, 945, 788, 768, 837, 945, 787, 769,
  837, 945, 788, 769, 837, 945, 787, 834,
  837, 945, 788, 834, 837, 913, 787, 837,
  913, 788, 837, 913, 787, 768, 837, 913,
  788, 768, 837, 913, 787, 769, 837, 913,
  788, 769, 837, 913, 787, 834, 837, 913,
  788, 834, 837, 951, 787, 837, 951, 788,
  837, 951, 787, 768, 837, 951, 788, 768,
  837, 951, 787, 769, 837, 951, 788, 769,
  837, 951, 787, 834, 837, 951, 788, 834,
  837, 919, 787, 837, 919, 788, 837, 919,
  787, 768, 837, 919, 788, 768, 837, 919,
  787, 769, 837, 919, 788, 769, 837, 919,
  787, 834, 837, 919, 788, 834, 837, 969,
  787, 837, 969, 788, 837, 969, 787, 768,
  837, 969, 788, 768, 837, 969, 787, 769,
  837, 969, 788, 769, 837, 969, 787, 834,
  837, 969, 788, 834, 837, 937, 787, 837,
  937, 788, 837, 937, 787, 768, 837, 937,
  788, 768, 837, 937, 787, 769, 837, 937,
  788, 769, 837, 937, 787, 834, 837, 937,
  788, 834, 837, 945, 774, 945, 772, 945,
  768, 837, 945, 837, 945, 769, 837, 945,
  834, 945, 834, 837, 913, 774, 913, 772,
  913, 768, 913, 769, 913, 837, 953, 168,
  834, 951, 768, 837, 951, 837, 951, 769,
  837, 951, 834, 951, 834, 837, 917, 768,
  917, 769, 919, 768, 919, 769, 919, 837,
  8127, 768, 8127, 769, 8127, 834, 953, 774,
  953, 772, 953, 776, 768, 953, 776, 769,
  953, 834, 953, 776, 834, 921, 774, 921,
  772, 921, 768, 921, 769, 8190, 768, 8190,
  769, 8190, 834, 965, 774, 965, 772, 965,
  776, 768, 965, 776, 769, 961, 787, 961,
  788, 965, 834, 965, 776, 834, 933, 774,
  933, 772, 933, 768, 933, 769, 929, 788,
  168, 768, 168, 769, 96, 969, 768, 837,
  969, 837, 969, 769, 837, 969, 834, 969,
  834, 837, 927, 768, 927, 769, 937, 768,
  937, 769, 937, 837, 180, 8194, 8195, 937,
  75, 65, 778, 8592, 824, 8594, 824, 8596,
  824, 8656, 824, 8660, 824, 8658, 824, 8707,
  824, 8712, 824, 8715, 824, 8739, 824, 8741,
  824, 8764, 824, 8771, 824, 8773, 824, 8776,
  824, 61, 824, 8801, 824, 8781, 824, 60,
  824, 62, 824, 8804, 824, 8805, 824, 8818,
  824, 8819, 824, 8822, 824, 8823, 824, 8826,
  824, 8827, 824, 8834, 824, 8835, 824, 8838,
  824, 8839, 824, 8866, 824, 8872, 824, 8873,
  824, 8875, 824, 8828, 824, 8829, 824, 8849,
  824, 8850, 824, 8882, 824, 8883, 824, 8884,
  824, 8885, 824, 12296, 12297, 10973, 824, 12363,
  12441, 12365, 12441, 12367, 12441, 12369, 12441, 12371,
  12441, 12373, 12441, 12375, 12441, 12377, 12441, 12379,
  12441, 12381, 12441, 12383, 12441, 12385, 12441, 12388,
  12441, 12390, 12441, 12392, 12441, 12399, 12441, 12399,
  12442, 12402, 12441, 12402, 12442, 12405, 12441, 12405,
  12442, 12408, 12441, 12408, 12442, 12411, 12441, 12411,
  12442, 12358, 12441, 12445, 12441, 12459, 12441, 12461,
  12441, 12463, 12441, 12465, 12441, 12467, 12441, 12469,
  12441, 12471, 12441, 12473, 12441, 12475, 12441, 12477,
  12441, 12479, 12441, 12481, 12441, 12484, 12441, 12486,
  12441, 12488, 12441, 12495, 12441, 12495, 12442, 12498,
  12441, 12498, 12442, 12501, 12441, 12501, 12442, 12504,
  12441, 12504, 12442, 12507, 12441, 12507, 12442, 12454,
  12441, 12527, 12441, 12528, 12441, 12529, 12441, 12530,
  12441, 12541, 12441, 36554, 36040, 28369, 20018, 21477,
  40860, 40860, 22865, 37329, 21895, 22856, 25078, 30313,
  32645, 34367, 34746, 35064, 37007, 27138, 27931, 28889,
  29662, 33853, 37226, 39409, 20098, 21365, 27396, 29211,
  34349, 40478, 23888, 28651, 34253, 35172, 25289, 33240,
  34847, 24266, 26391, 28010, 29436, 37070, 20358, 20919,
  21214, 25796, 27347, 29200, 30439, 32769, 34310, 34396,
  36335, 38706, 39791, 40442, 30860, 31103, 32160, 33737,
  37636, 40575, 35542, 22751, 24324, 31840, 32894, 29282,
  30922, 36034, 38647, 22744, 23650, 27155, 28122, 28431,
  32047, 32311, 38475, 21202, 32907, 20956, 20940, 31260,
  32190, 33777, 38517, 35712, 25295, 27138, 35582, 20025,
  23527, 24594, 29575, 30064, 21271, 30971, 20415, 24489,
  19981, 27852, 25976, 32034, 21443, 22622, 30465, 33865,
  35498, 27578, 36784, 27784, 25342, 33509, 25504, 30053,
  20142, 20841, 20937, 26753, 31975, 33391, 35538, 37327,
  21237, 21570, 22899, 24300, 26053, 28670, 31018, 38317,
  39530, 40599, 40654, 21147, 26310, 27511, 36706, 24180,
  24976, 25088, 25754, 28451, 29001, 29833, 31178, 32244,
  32879, 36646, 34030, 36899, 37706, 21015, 21155, 21693,
  28872, 35010, 35498, 24265, 24565, 25467, 27566, 31806,
  29557, 20196, 22265, 23527, 23994, 24604, 29618, 29801,
  32666, 32838, 37428, 38646, 38728, 38936, 20363, 31150,
  37300, 38584, 24801, 20102, 20698, 23534, 23615, 26009,
  27138, 29134, 30274, 34044, 36988, 40845, 26248, 38446,
  21129, 26491, 26611, 27969, 28316, 29705, 30041, 30827,
  32016, 39006, 20845, 25134, 38520, 20523, 23833, 28138,
  36650, 24459, 24900, 26647, 29575, 38534, 21033, 21519,
  23653, 26131, 26446, 26792, 27877, 29702, 30178, 32633,
  35023, 35041, 37324, 38626, 21311, 28346, 21533, 29136,
  29848, 34298, 38563, 40023, 40607, 26519, 28107, 33256,
  31435, 31520, 31890, 29376, 28825, 35672, 20160, 33590,
  21050, 20999, 24230, 25299, 31958, 23429, 27934, 26292,
  36667, 34892, 38477, 35211, 24275, 20800, 21952, 22618,
  26228, 20958, 29482, 30410, 31036, 31070, 31077, 31119,
  38742, 31934, 32701, 34322, 35576, 36920, 37117, 39151,
  39164, 39208, 40372, 20398, 20711, 20813, 21193, 21220,
  21329, 21917, 22022, 22120, 22592, 22696, 23652, 23662,
  24724, 24936, 24974, 25074, 25935, 26082, 26257, 26757,
  28023, 28186, 28450, 29038, 29227, 29730, 30865, 31038,
  31049, 31048, 31056, 31062, 31069, 31117, 31118, 31296,
  31361, 31680, 32244, 32265, 32321, 32626, 32773, 33261,
  33401, 33401, 33879, 35088, 35222, 35585, 35641, 36051,
  36104, 36790, 36920, 38627, 38911, 38971, 1497, 1460,
  1522, 1463, 1513, 1473, 1513, 1474, 1513, 1468,
  1473, 1513, 1468, 1474, 1488, 1463, 1488, 1464,
  1488, 1468, 1489, 1468, 1490, 1468, 1491, 1468,
  1492, 1468, 1493, 1468, 1494, 1468, 1496, 1468,
  1497, 1468, 1498, 1468, 1499, 1468, 1500, 1468,
  1502, 1468, 1504, 1468, 1505, 1468, 1507, 1468,
  1508, 1468, 1510, 1468, 1511, 1468, 1512, 1468,
  1513, 1468, 1514, 1468, 1493, 1465, 1489, 1471,
  1499, 1471, 1508, 1471, 119127, 119141, 119128, 119141,
  119128, 119141, 119150, 119128, 119141, 119151, 119128, 119141,
  119152, 119128, 119141, 119153, 119128, 119141, 119154, 119225,
  119141, 119226, 119141, 119225, 119141, 119150, 119226, 119141,
  119150, 119225, 119141, 119151, 119226, 119141, 119151, 20029,
  20024, 20033, 131362, 20320, 20398, 20411, 20482, 20602,
  20633, 20711, 20687, 13470, 132666, 20813, 20820, 20836,
  20855, 132380, 13497, 20839, 20877, 132427, 20887, 20900,
  20172, 20908, 20917, 168415, 20981, 20995, 13535, 21051,
  21062, 21106, 21111, 13589, 21191, 21193, 21220, 21242,
  21253, 21254, 21271, 21321, 21329, 21338, 21363, 21373,
  21375, 21375, 21375, 133676, 28784, 21450, 21471, 133987,
  21483, 21489, 21510, 21662, 21560, 21576, 21608, 21666,
  21750, 21776, 21843, 21859, 21892, 21892, 21913, 21931,
  21939, 21954, 22294, 22022, 22295, 22097, 22132, 20999,
  22766, 22478, 22516, 22541, 22411, 22578, 22577, 22700,
  136420, 22770, 22775, 22790, 22810, 22818, 22882, 136872,
  136938, 23020, 23067, 23079, 23000, 23142, 14062, 136042,
  23304, 23358, 23358, 137672, 23491, 23512, 23527, 23539,
  138008, 23551, 23558, 24371, 23586, 14209, 23648, 23662,
  23744, 23693, 138724, 23875, 138726, 23918, 23915, 23932,
  24033, 24034, 14383, 24061, 24104, 24125, 24169, 14434,
  139651, 14460, 24240, 24243, 24246, 24266, 172946, 24318,
  140081, 140081, 33281, 24354, 24354, 14535, 144056, 156122,
  24418, 24427, 14563, 24474, 24525, 24535, 24569, 24705,
  14650, 14620, 24724, 141012, 24775, 24904, 24908, 24910,
  24908, 24954, 24974, 25010, 24996, 25007, 25054, 25074,
  25078, 25104, 25115, 25181, 25265, 25300, 25424, 142092,
  25405, 25340, 25448, 25475, 25572, 142321, 25634, 25541,
  25513, 14894, 25705, 25726, 25757, 25719, 14956, 25935,
  25964, 143370, 26083, 26360, 26185, 15129, 26257, 15112,
  15076, 20882, 20885, 26368, 26268, 32941, 17369, 26391,
  26395, 26401, 26462, 26451, 144323, 15177, 26618, 26501,
  26706, 26757, 144493, 26766, 26655, 26900, 15261, 26946,
  27043, 27114, 27304, 145059, 27355, 15384, 27425, 145575,
  27476, 15438, 27506, 27551, 27578, 27579, 146061, 138507,
  146170, 27726, 146620, 27839, 27853, 27751, 27926, 27966,
  28023, 27969, 28009, 28024, 28037, 146718, 27956, 28207,
  28270, 15667, 28363, 28359, 147153, 28153, 28526, 147294,
  147342, 28614, 28729, 28702, 28699, 15766, 28746, 28797,
  28791, 28845, 132389, 28997, 148067, 29084, 17323, 29224,
  29237, 29264, 149000, 29312, 29333, 149301, 149524, 29562,
  29579, 16044, 29605, 16056, 16056, 29767, 29788, 29809,
  29829, 29898, 16155, 29988, 150582, 30014, 150674, 30064,
  139679, 30224, 151457, 151480, 151620, 16380, 16392, 30452,
  151795, 151794, 151833, 151859, 30494, 30495, 30495, 30538,
  16441, 30603, 16454, 16534, 152605, 30798, 30860, 30924,
  16611, 153126, 31062, 153242, 153285, 31119, 31211, 16687,
  31296, 31306, 31311, 153980, 154279, 154279, 31406, 16898,
  154539, 31686, 31689, 16935, 154752, 31954, 17056, 31976,
  31971, 32000, 155526, 32099, 17153, 32199, 32258, 32325,
  17204, 156200, 156231, 17241, 156377, 32634, 156478, 32661,
  32762, 32773, 156890, 156963, 32864, 157096, 32880, 144223,
  17365, 32946, 33027, 17419, 33086, 23221, 157607, 157621,
  144275, 144284, 33281, 33284, 36766, 17515, 33425, 33419,
  33437, 21171, 33457, 33459, 33469, 33510, 158524, 33509,
  33565, 33635, 33709, 33571, 33725, 33767, 33879, 33619,
  33738, 33740, 33756, 158774, 159083, 158933, 17707, 34033,
  34035, 34070, 160714, 34148, 159532, 17757, 17761, 159665,
  159954, 17771, 34384, 34396, 34407, 34409, 34473, 34440,
  34574, 34530, 34681, 34600, 34667, 34694, 19799, 34785,
  34817, 17913, 34912, 34915, 161383, 35031, 35038, 17973,
  35066, 13499, 161966, 162150, 18110, 18119, 35488, 35565,
  35722, 35925, 162984, 36011, 36033, 36123, 36215, 163631,
  133124, 36299, 36284, 36336, 133342, 36564, 36664, 165330,
  165357, 37012, 37105, 37137, 165678, 37147, 37432, 37591,
  37592, 37500, 37881, 37909, 166906, 38283, 18837, 38327,
  167287, 18918, 38595, 23986, 38691, 168261, 168474, 19054,
  19062, 38880, 168970, 19122, 169110, 38923, 38923, 38953,
  169398, 39138, 19251, 39209, 39335, 39362, 39422, 19406,
  170800, 39698, 40000, 40189, 19662, 19693, 40295, 172238,
  19704, 172293, 172558, 172689, 40635, 19798, 40697, 40702,
  40709, 40719, 40726, 40763, 173568
};

c_global static const krb5_ui_4 _uckdcmp_size = 10282;

c_global static const krb5_ui_4 _uckdcmp_nodes[10283] = {
  160, 0, 168, 1, 170, 3, 175, 4,
  178, 6, 179, 7, 180, 8, 181, 10,
  184, 11, 185, 13, 186, 14, 188, 15,
  189, 18, 190, 21, 192, 24, 193, 26,
  194, 28, 195, 30, 196, 32, 197, 34,
  199, 36, 200, 38, 201, 40, 202, 42,
  203, 44, 204, 46, 205, 48, 206, 50,
  207, 52, 209, 54, 210, 56, 211, 58,
  212, 60, 213, 62, 214, 64, 217, 66,
  218, 68, 219, 70, 220, 72, 221, 74,
  224, 76, 225, 78, 226, 80, 227, 82,
  228, 84, 229, 86, 231, 88, 232, 90,
  233, 92, 234, 94, 235, 96, 236, 98,
  237, 100, 238, 102, 239, 104, 241, 106,
  242, 108, 243, 110, 244, 112, 245, 114,
  246, 116, 249, 118, 250, 120, 251, 122,
  252, 124, 253, 126, 255, 128, 256, 130,
  257, 132, 258, 134, 259, 136, 260, 138,
  261, 140, 262, 142, 263, 144, 264, 146,
  265, 148, 266, 150, 267, 152, 268, 154,
  269, 156, 270, 158, 271, 160, 274, 162,
  275, 164, 276, 166, 277, 168, 278, 170,
  279, 172, 280, 174, 281, 176, 282, 178,
  283, 180, 284, 182, 285, 184, 286, 186,
  287, 188, 288, 190, 289, 192, 290, 194,
  291, 196, 292, 198, 293, 200, 296, 202,
  297, 204, 298, 206, 299, 208, 300, 210,
  301, 212, 302, 214, 303, 216, 304, 218,
  306, 220, 307, 222, 308, 224, 309, 226,
  310, 228, 311, 230, 313, 232, 314, 234,
  315, 236, 316, 238, 317, 240, 318, 242,
  319, 244, 320, 246, 323, 248, 324, 250,
  325, 252, 326, 254, 327, 256, 328, 258,
  329, 260, 332, 262, 333, 264, 334, 266,
  335, 268, 336, 270, 337, 272, 340, 274,
  341, 276, 342, 278, 343, 280, 344, 282,
  345, 284, 346, 286, 347, 288, 348, 290,
  349, 292, 350, 294, 351, 296, 352, 298,
  353, 300, 354, 302, 355, 304, 356, 306,
  357, 308, 360, 310, 361, 312, 362, 314,
  363, 316, 364, 318, 365, 320, 366, 322,
  367, 324, 368, 326, 369, 328, 370, 330,
  371, 332, 372, 334, 373, 336, 374, 338,
  375, 340, 376, 342, 377, 344, 378, 346,
  379, 348, 380, 350, 381, 352, 382, 354,
  383, 356, 416, 357, 417, 359, 431, 361,
  432, 363, 452, 365, 453, 368, 454, 371,
  455, 374, 456, 376, 457, 378, 458, 380,
  459, 382, 460, 384, 461, 386, 462, 388,
  463, 390, 464, 392, 465, 394, 466, 396,
  467, 398, 468, 400, 469, 402, 470, 405,
  471, 408, 472, 411, 473, 414, 474, 417,
  475, 420, 476, 423, 478, 426, 479, 429,
  480, 432, 481, 435, 482, 438, 483, 440,
  486, 442, 487, 444, 488, 446, 489, 448,
  490, 450, 491, 452, 492, 454, 493, 457,
  494, 460, 495, 462, 496, 464, 497, 466,
  498, 468, 499, 470, 500, 472, 501, 474,
  504, 476, 505, 478, 506, 480, 507, 483,
  508, 486, 509, 488, 510, 490, 511, 492,
  512, 494, 513, 496, 514, 498, 515, 500,
  516, 502, 517, 504, 518, 506, 519, 508,
  520, 510, 521, 512, 522, 514, 523, 516,
  524, 518, 525, 520, 526, 522, 527, 524,
  528, 526, 529, 528, 530, 530, 531, 532,
  532, 534, 533, 536, 534, 538, 535, 540,
  536, 542, 537, 544, 538, 546, 539, 548,
  542, 550, 543, 552, 550, 554, 551, 556,
  552, 558, 553, 560, 554, 562, 555, 565,
  556, 568, 557, 571, 558, 574, 559, 576,
  560, 578, 561, 581, 562, 584, 563, 586,
  688, 588, 689, 589, 690, 590, 691, 591,
  692, 592, 693, 593, 694, 594, 695, 595,
  696, 596, 728, 597, 729, 599, 730, 601,
  731, 603, 732, 605, 733, 607, 736, 609,
  737, 610, 738, 611, 739, 612, 740, 613,
  832, 614, 833, 615, 835, 616, 836, 617,
  884, 619, 890, 620, 894, 622, 900, 623,
  901, 625, 902, 628, 903, 630, 904, 631,
  905, 633, 906, 635, 908, 637, 910, 639,
  911, 641, 912, 643, 938, 646, 939, 648,
  940, 650, 941, 652, 942, 654, 943, 656,
  944, 658, 970, 661, 971, 663, 972, 665,
  973, 667, 974, 669, 976, 671, 977, 672,
  978, 673, 979, 674, 980, 676, 981, 678,
  982, 679, 1008, 680, 1009, 681, 1010, 682,
  1012, 683, 1013, 684, 1024, 685, 1025, 687,
  1027, 689, 1031, 691, 1036, 693, 1037, 695,
  1038, 697, 1049, 699, 1081, 701, 1104, 703,
  1105, 705, 1107, 707, 1111, 709, 1116, 711,
  1117, 713, 1118, 715, 1142, 717, 1143, 719,
  1217, 721, 1218, 723, 1232, 725, 1233, 727,
  1234, 729, 1235, 731, 1238, 733, 1239, 735,
  1242, 737, 1243, 739, 1244, 741, 1245, 743,
  1246, 745, 1247, 747, 1250, 749, 1251, 751,
  1252, 753, 1253, 755, 1254, 757, 1255, 759,
  1258, 761, 1259, 763, 1260, 765, 1261, 767,
  1262, 769, 1263, 771, 1264, 773, 1265, 775,
  1266, 777, 1267, 779, 1268, 781, 1269, 783,
  1272, 785, 1273, 787, 1415, 789, 1570, 791,
  1571, 793, 1572, 795, 1573, 797, 1574, 799,
  1653, 801, 1654, 803, 1655, 805, 1656, 807,
  1728, 809, 1730, 811, 1747, 813, 2345, 815,
  2353, 817, 2356, 819, 2392, 821, 2393, 823,
  2394, 825, 2395, 827, 2396, 829, 2397, 831,
  2398, 833, 2399, 835, 2507, 837, 2508, 839,
  2524, 841, 2525, 843, 2527, 845, 2611, 847,
  2614, 849, 2649, 851, 2650, 853, 2651, 855,
  2654, 857, 2888, 859, 2891, 861, 2892, 863,
  2908, 865, 2909, 867, 2964, 869, 3018, 871,
  3019, 873, 3020, 875, 3144, 877, 3264, 879,
  3271, 881, 3272, 883, 3274, 885, 3275, 887,
  3402, 890, 3403, 892, 3404, 894, 3546, 896,
  3548, 898, 3549, 900, 3550, 903, 3635, 905,
  3763, 907, 3804, 909, 3805, 911, 3852, 913,
  3907, 914, 3917, 916, 3922, 918, 3927, 920,
  3932, 922, 3945, 924, 3955, 926, 3957, 928,
  3958, 930, 3959, 932, 3960, 935, 3961, 937,
  3969, 940, 3987, 942, 3997, 944, 4002, 946,
  4007, 948, 4012, 950, 4025, 952, 4134, 954,
  7680, 956, 7681, 958, 7682, 960, 7683, 962,
  7684, 964, 7685, 966, 7686, 968, 7687, 970,
  7688, 972, 7689, 975, 7690, 978, 7691, 980,
  7692, 982, 7693, 984, 7694, 986, 7695, 988,
  7696, 990, 7697, 992, 7698, 994, 7699, 996,
  7700, 998, 7701, 1001, 7702, 1004, 7703, 1007,
  7704, 1010, 7705, 1012, 7706, 1014, 7707, 1016,
  7708, 1018, 7709, 1021, 7710, 1024, 7711, 1026,
  7712, 1028, 7713, 1030, 7714, 1032, 7715, 1034,
  7716, 1036, 7717, 1038, 7718, 1040, 7719, 1042,
  7720, 1044, 7721, 1046, 7722, 1048, 7723, 1050,
  7724, 1052, 7725, 1054, 7726, 1056, 7727, 1059,
  7728, 1062, 7729, 1064, 7730, 1066, 7731, 1068,
  7732, 1070, 7733, 1072, 7734, 1074, 7735, 1076,
  7736, 1078, 7737, 1081, 7738, 1084, 7739, 1086,
  7740, 1088, 7741, 1090, 7742, 1092, 7743, 1094,
  7744, 1096, 7745, 1098, 7746, 1100, 7747, 1102,
  7748, 1104, 7749, 1106, 7750, 1108, 7751, 1110,
  7752, 1112, 7753, 1114, 7754, 1116, 7755, 1118,
  7756, 1120, 7757, 1123, 7758, 1126, 7759, 1129,
  7760, 1132, 7761, 1135, 7762, 1138, 7763, 1141,
  7764, 1144, 7765, 1146, 7766, 1148, 7767, 1150,
  7768, 1152, 7769, 1154, 7770, 1156, 7771, 1158,
  7772, 1160, 7773, 1163, 7774, 1166, 7775, 1168,
  7776, 1170, 7777, 1172, 7778, 1174, 7779, 1176,
  7780, 1178, 7781, 1181, 7782, 1184, 7783, 1187,
  7784, 1190, 7785, 1193, 7786, 1196, 7787, 1198,
  7788, 1200, 7789, 1202, 7790, 1204, 7791, 1206,
  7792, 1208, 7793, 1210, 7794, 1212, 7795, 1214,
  7796, 1216, 7797, 1218, 7798, 1220, 7799, 1222,
  7800, 1224, 7801, 1227, 7802, 1230, 7803, 1233,
  7804, 1236, 7805, 1238, 7806, 1240, 7807, 1242,
  7808, 1244, 7809, 1246, 7810, 1248, 7811, 1250,
  7812, 1252, 7813, 1254, 7814, 1256, 7815, 1258,
  7816, 1260, 7817, 1262, 7818, 1264, 7819, 1266,
  7820, 1268, 7821, 1270, 7822, 1272, 7823, 1274,
  7824, 1276, 7825, 1278, 7826, 1280, 7827, 1282,
  7828, 1284, 7829, 1286, 7830, 1288, 7831, 1290,
  7832, 1292, 7833, 1294, 7834, 1296, 7835, 1298,
  7840, 1300, 7841, 1302, 7842, 1304, 7843, 1306,
  7844, 1308, 7845, 1311, 7846, 1314, 7847, 1317,
  7848, 1320, 7849, 1323, 7850, 1326, 7851, 1329,
  7852, 1332, 7853, 1335, 7854, 1338, 7855, 1341,
  7856, 1344, 7857, 1347, 7858, 1350, 7859, 1353,
  7860, 1356, 7861, 1359, 7862, 1362, 7863, 1365,
  7864, 1368, 7865, 1370, 7866, 1372, 7867, 1374,
  7868, 1376, 7869, 1378, 7870, 1380, 7871, 1383,
  7872, 1386, 7873, 1389, 7874, 1392, 7875, 1395,
  7876, 1398, 7877, 1401, 7878, 1404, 7879, 1407,
  7880, 1410, 7881, 1412, 7882, 1414, 7883, 1416,
  7884, 1418, 7885, 1420, 7886, 1422, 7887, 1424,
  7888, 1426, 7889, 1429, 7890, 1432, 7891, 1435,
  7892, 1438, 7893, 1441, 7894, 1444, 7895, 1447,
  7896, 1450, 7897, 1453, 7898, 1456, 7899, 1459,
  7900, 1462, 7901, 1465, 7902, 1468, 7903, 1471,
  7904, 1474, 7905, 1477, 7906, 1480, 7907, 1483,
  7908, 1486, 7909, 1488, 7910, 1490, 7911, 1492,
  7912, 1494, 7913, 1497, 7914, 1500, 7915, 1503,
  7916, 1506, 7917, 1509, 7918, 1512, 7919, 1515,
  7920, 1518, 7921, 1521, 7922, 1524, 7923, 1526,
  7924, 1528, 7925, 1530, 7926, 1532, 7927, 1534,
  7928, 1536, 7929, 1538, 7936, 1540, 7937, 1542,
  7938, 1544, 7939, 1547, 7940, 1550, 7941, 1553,
  7942, 1556, 7943, 1559, 7944, 1562, 7945, 1564,
  7946, 1566, 7947, 1569, 7948, 1572, 7949, 1575,
  7950, 1578, 7951, 1581, 7952, 1584, 7953, 1586,
  7954, 1588, 7955, 1591, 7956, 1594, 7957, 1597,
  7960, 1600, 7961, 1602, 7962, 1604, 7963, 1607,
  7964, 1610, 7965, 1613, 7968, 1616, 7969, 1618,
  7970, 1620, 7971, 1623, 7972, 1626, 7973, 1629,
  7974, 1632, 7975, 1635, 7976, 1638, 7977, 1640,
  7978, 1642, 7979, 1645, 7980, 1648, 7981, 1651,
  7982, 1654, 7983, 1657, 7984, 1660, 7985, 1662,
  7986, 1664, 7987, 1667, 7988, 1670, 7989, 1673,
  7990, 1676, 7991, 1679, 7992, 1682, 7993, 1684,
  7994, 1686, 7995, 1689, 7996, 1692, 7997, 1695,
  7998, 1698, 7999, 1701, 8000, 1704, 8001, 1706,
  8002, 1708, 8003, 1711, 8004, 1714, 8005, 1717,
  8008, 1720, 8009, 1722, 8010, 1724, 8011, 1727,
  8012, 1730, 8013, 1733, 8016, 1736, 8017, 1738,
  8018, 1740, 8019, 1743, 8020, 1746, 8021, 1749,
  8022, 1752, 8023, 1755, 8025, 1758, 8027, 1760,
  8029, 1763, 8031, 1766, 8032, 1769, 8033, 1771,
  8034, 1773, 8035, 1776, 8036, 1779, 8037, 1782,
  8038, 1785, 8039, 1788, 8040, 1791, 8041, 1793,
  8042, 1795, 8043, 1798, 8044, 1801, 8045, 1804,
  8046, 1807, 8047, 1810, 8048, 1813, 8049, 1815,
  8050, 1817, 8051, 1819, 8052, 1821, 8053, 1823,
  8054, 1825, 8055, 1827, 8056, 1829, 8057, 1831,
  8058, 1833, 8059, 1835, 8060, 1837, 8061, 1839,
  8064, 1841, 8065, 1844, 8066, 1847, 8067, 1851,
  8068, 1855, 8069, 1859, 8070, 1863, 8071, 1867,
  8072, 1871, 8073, 1874, 8074, 1877, 8075, 1881,
  8076, 1885, 8077, 1889, 8078, 1893, 8079, 1897,
  8080, 1901, 8081, 1904, 8082, 1907, 8083, 1911,
  8084, 1915, 8085, 1919, 8086, 1923, 8087, 1927,
  8088, 1931, 8089, 1934, 8090, 1937, 8091, 1941,
  8092, 1945, 8093, 1949, 8094, 1953, 8095, 1957,
  8096, 1961, 8097, 1964, 8098, 1967, 8099, 1971,
  8100, 1975, 8101, 1979, 8102, 1983, 8103, 1987,
  8104, 1991, 8105, 1994, 8106, 1997, 8107, 2001,
  8108, 2005, 8109, 2009, 8110, 2013, 8111, 2017,
  8112, 2021, 8113, 2023, 8114, 2025, 8115, 2028,
  8116, 2030, 8118, 2033, 8119, 2035, 8120, 2038,
  8121, 2040, 8122, 2042, 8123, 2044, 8124, 2046,
  8125, 2048, 8126, 2050, 8127, 2051, 8128, 2053,
  8129, 2055, 8130, 2058, 8131, 2061, 8132, 2063,
  8134, 2066, 8135, 2068, 8136, 2071, 8137, 2073,
  8138, 2075, 8139, 2077, 8140, 2079, 8141, 2081,
  8142, 2084, 8143, 2087, 8144, 2090, 8145, 2092,
  8146, 2094, 8147, 2097, 8150, 2100, 8151, 2102,
  8152, 2105, 8153, 2107, 8154, 2109, 8155, 2111,
  8157, 2113, 8158, 2116, 8159, 2119, 8160, 2122,
  8161, 2124, 8162, 2126, 8163, 2129, 8164, 2132,
  8165, 2134, 8166, 2136, 8167, 2138, 8168, 2141,
  8169, 2143, 8170, 2145, 8171, 2147, 8172, 2149,
  8173, 2151, 8174, 2154, 8175, 2157, 8178, 2158,
  8179, 2161, 8180, 2163, 8182, 2166, 8183, 2168,
  8184, 2171, 8185, 2173, 8186, 2175, 8187, 2177,
  8188, 2179, 8189, 2181, 8190, 2183, 8192, 2185,
  8193, 2186, 8194, 2187, 8195, 2188, 8196, 2189,
  8197, 2190, 8198, 2191, 8199, 2192, 8200, 2193,
  8201, 2194, 8202, 2195, 8209, 2196, 8215, 2197,
  8228, 2199, 8229, 2200, 8230, 2202, 8239, 2205,
  8243, 2206, 8244, 2208, 8246, 2211, 8247, 2213,
  8252, 2216, 8254, 2218, 8263, 2220, 8264, 2222,
  8265, 2224, 8279, 2226, 8287, 2230, 8304, 2231,
  8305, 2232, 8308, 2233, 8309, 2234, 8310, 2235,
  8311, 2236, 8312, 2237, 8313, 2238, 8314, 2239,
  8315, 2240, 8316, 2241, 8317, 2242, 8318, 2243,
  8319, 2244, 8320, 2245, 8321, 2246, 8322, 2247,
  8323, 2248, 8324, 2249, 8325, 2250, 8326, 2251,
  8327, 2252, 8328, 2253, 8329, 2254, 8330, 2255,
  8331, 2256, 8332, 2257, 8333, 2258, 8334, 2259,
  8360, 2260, 8448, 2262, 8449, 2265, 8450, 2268,
  8451, 2269, 8453, 2271, 8454, 2274, 8455, 2277,
  8457, 2278, 8458, 2280, 8459, 2281, 8460, 2282,
  8461, 2283, 8462, 2284, 8463, 2285, 8464, 2286,
  8465, 2287, 8466, 2288, 8467, 2289, 8469, 2290,
  8470, 2291, 8473, 2293, 8474, 2294, 8475, 2295,
  8476, 2296, 8477, 2297, 8480, 2298, 8481, 2300,
  8482, 2303, 8484, 2305, 8486, 2306, 8488, 2307,
  8490, 2308, 8491, 2309, 8492, 2311, 8493, 2312,
  8495, 2313, 8496, 2314, 8497, 2315, 8499, 2316,
  8500, 2317, 8501, 2318, 8502, 2319, 8503, 2320,
  8504, 2321, 8505, 2322, 8509, 2323, 8510, 2324,
  8511, 2325, 8512, 2326, 8517, 2327, 8518, 2328,
  8519, 2329, 8520, 2330, 8521, 2331, 8531, 2332,
  8532, 2335, 8533, 2338, 8534, 2341, 8535, 2344,
  8536, 2347, 8537, 2350, 8538, 2353, 8539, 2356,
  8540, 2359, 8541, 2362, 8542, 2365, 8543, 2368,
  8544, 2370, 8545, 2371, 8546, 2373, 8547, 2376,
  8548, 2378, 8549, 2379, 8550, 2381, 8551, 2384,
  8552, 2388, 8553, 2390, 8554, 2391, 8555, 2393,
  8556, 2396, 8557, 2397, 8558, 2398, 8559, 2399,
  8560, 2400, 8561, 2401, 8562, 2403, 8563, 2406,
  8564, 2408, 8565, 2409, 8566, 2411, 8567, 2414,
  8568, 2418, 8569, 2420, 8570, 2421, 8571, 2423,
  8572, 2426, 8573, 2427, 8574, 2428, 8575, 2429,
  8602, 2430, 8603, 2432, 8622, 2434, 8653, 2436,
  8654, 2438, 8655, 2440, 8708, 2442, 8713, 2444,
  8716, 2446, 8740, 2448, 8742, 2450, 8748, 2452,
  8749, 2454, 8751, 2457, 8752, 2459, 8769, 2462,
  8772, 2464, 8775, 2466, 8777, 2468, 8800, 2470,
  8802, 2472, 8813, 2474, 8814, 2476, 8815, 2478,
  8816, 2480, 8817, 2482, 8820, 2484, 8821, 2486,
  8824, 2488, 8825, 2490, 8832, 2492, 8833, 2494,
  8836, 2496, 8837, 2498, 8840, 2500, 8841, 2502,
  8876, 2504, 8877, 2506, 8878, 2508, 8879, 2510,
  8928, 2512, 8929, 2514, 8930, 2516, 8931, 2518,
  8938, 2520, 8939, 2522, 8940, 2524, 8941, 2526,
  9001, 2528, 9002, 2529, 9312, 2530, 9313, 2531,
  9314, 2532, 9315, 2533, 9316, 2534, 9317, 2535,
  9318, 2536, 9319, 2537, 9320, 2538, 9321, 2539,
  9322, 2541, 9323, 2543, 9324, 2545, 9325, 2547,
  9326, 2549, 9327, 2551, 9328, 2553, 9329, 2555,
  9330, 2557, 9331, 2559, 9332, 2561, 9333, 2564,
  9334, 2567, 9335, 2570, 9336, 2573, 9337, 2576,
  9338, 2579, 9339, 2582, 9340, 2585, 9341, 2588,
  9342, 2592, 9343, 2596, 9344, 2600, 9345, 2604,
  9346, 2608, 9347, 2612, 9348, 2616, 9349, 2620,
  9350, 2624, 9351, 2628, 9352, 2632, 9353, 2634,
  9354, 2636, 9355, 2638, 9356, 2640, 9357, 2642,
  9358, 2644, 9359, 2646, 9360, 2648, 9361, 2650,
  9362, 2653, 9363, 2656, 9364, 2659, 9365, 2662,
  9366, 2665, 9367, 2668, 9368, 2671, 9369, 2674,
  9370, 2677, 9371, 2680, 9372, 2683, 9373, 2686,
  9374, 2689, 9375, 2692, 9376, 2695, 9377, 2698,
  9378, 2701, 9379, 2704, 9380, 2707, 9381, 2710,
  9382, 2713, 9383, 2716, 9384, 2719, 9385, 2722,
  9386, 2725, 9387, 2728, 9388, 2731, 9389, 2734,
  9390, 2737, 9391, 2740, 9392, 2743, 9393, 2746,
  9394, 2749, 9395, 2752, 9396, 2755, 9397, 2758,
  9398, 2761, 9399, 2762, 9400, 2763, 9401, 2764,
  9402, 2765, 9403, 2766, 9404, 2767, 9405, 2768,
  9406, 2769, 9407, 2770, 9408, 2771, 9409, 2772,
  9410, 2773, 9411, 2774, 9412, 2775, 9413, 2776,
  9414, 2777, 9415, 2778, 9416, 2779, 9417, 2780,
  9418, 2781, 9419, 2782, 9420, 2783, 9421, 2784,
  9422, 2785, 9423, 2786, 9424, 2787, 9425, 2788,
  9426, 2789, 9427, 2790, 9428, 2791, 9429, 2792,
  9430, 2793, 9431, 2794, 9432, 2795, 9433, 2796,
  9434, 2797, 9435, 2798, 9436, 2799, 9437, 2800,
  9438, 2801, 9439, 2802, 9440, 2803, 9441, 2804,
  9442, 2805, 9443, 2806, 9444, 2807, 9445, 2808,
  9446, 2809, 9447, 2810, 9448, 2811, 9449, 2812,
  9450, 2813, 10764, 2814, 10868, 2818, 10869, 2821,
  10870, 2823, 10972, 2826, 11935, 2828, 12019, 2829,
  12032, 2830, 12033, 2831, 12034, 2832, 12035, 2833,
  12036, 2834, 12037, 2835, 12038, 2836, 12039, 2837,
  12040, 2838, 12041, 2839, 12042, 2840, 12043, 2841,
  12044, 2842, 12045, 2843, 12046, 2844, 12047, 2845,
  12048, 2846, 12049, 2847, 12050, 2848, 12051, 2849,
  12052, 2850, 12053, 2851, 12054, 2852, 12055, 2853,
  12056, 2854, 12057, 2855, 12058, 2856, 12059, 2857,
  12060, 2858, 12061, 2859, 12062, 2860, 12063, 2861,
  12064, 2862, 12065, 2863, 12066, 2864, 12067, 2865,
  12068, 2866, 12069, 2867, 12070, 2868, 12071, 2869,
  12072, 2870, 12073, 2871, 12074, 2872, 12075, 2873,
  12076, 2874, 12077, 2875, 12078, 2876, 12079, 2877,
  12080, 2878, 12081, 2879, 12082, 2880, 12083, 2881,
  12084, 2882, 12085, 2883, 12086, 2884, 12087, 2885,
  12088, 2886, 12089, 2887, 12090, 2888, 12091, 2889,
  12092, 2890, 12093, 2891, 12094, 2892, 12095, 2893,
  12096, 2894, 12097, 2895, 12098, 2896, 12099, 2897,
  12100, 2898, 12101, 2899, 12102, 2900, 12103, 2901,
  12104, 2902, 12105, 2903, 12106, 2904, 12107, 2905,
  12108, 2906, 12109, 2907, 12110, 2908, 12111, 2909,
  12112, 2910, 12113, 2911, 12114, 2912, 12115, 2913,
  12116, 2914, 12117, 2915, 12118, 2916, 12119, 2917,
  12120, 2918, 12121, 2919, 12122, 2920, 12123, 2921,
  12124, 2922, 12125, 2923, 12126, 2924, 12127, 2925,
  12128, 2926, 12129, 2927, 12130, 2928, 12131, 2929,
  12132, 2930, 12133, 2931, 12134, 2932, 12135, 2933,
  12136, 2934, 12137, 2935, 12138, 2936, 12139, 2937,
  12140, 2938, 12141, 2939, 12142, 2940, 12143, 2941,
  12144, 2942, 12145, 2943, 12146, 2944, 12147, 2945,
  12148, 2946, 12149, 2947, 12150, 2948, 12151, 2949,
  12152, 2950, 12153, 2951, 12154, 2952, 12155, 2953,
  12156, 2954, 12157, 2955, 12158, 2956, 12159, 2957,
  12160, 2958, 12161, 2959, 12162, 2960, 12163, 2961,
  12164, 2962, 12165, 2963, 12166, 2964, 12167, 2965,
  12168, 2966, 12169, 2967, 12170, 2968, 12171, 2969,
  12172, 2970, 12173, 2971, 12174, 2972, 12175, 2973,
  12176, 2974, 12177, 2975, 12178, 2976, 12179, 2977,
  12180, 2978, 12181, 2979, 12182, 2980, 12183, 2981,
  12184, 2982, 12185, 2983, 12186, 2984, 12187, 2985,
  12188, 2986, 12189, 2987, 12190, 2988, 12191, 2989,
  12192, 2990, 12193, 2991, 12194, 2992, 12195, 2993,
  12196, 2994, 12197, 2995, 12198, 2996, 12199, 2997,
  12200, 2998, 12201, 2999, 12202, 3000, 12203, 3001,
  12204, 3002, 12205, 3003, 12206, 3004, 12207, 3005,
  12208, 3006, 12209, 3007, 12210, 3008, 12211, 3009,
  12212, 3010, 12213, 3011, 12214, 3012, 12215, 3013,
  12216, 3014, 12217, 3015, 12218, 3016, 12219, 3017,
  12220, 3018, 12221, 3019, 12222, 3020, 12223, 3021,
  12224, 3022, 12225, 3023, 12226, 3024, 12227, 3025,
  12228, 3026, 12229, 3027, 12230, 3028, 12231, 3029,
  12232, 3030, 12233, 3031, 12234, 3032, 12235, 3033,
  12236, 3034, 12237, 3035, 12238, 3036, 12239, 3037,
  12240, 3038, 12241, 3039, 12242, 3040, 12243, 3041,
  12244, 3042, 12245, 3043, 12288, 3044, 12342, 3045,
  12344, 3046, 12345, 3047, 12346, 3048, 12364, 3049,
  12366, 3051, 12368, 3053, 12370, 3055, 12372, 3057,
  12374, 3059, 12376, 3061, 12378, 3063, 12380, 3065,
  12382, 3067, 12384, 3069, 12386, 3071, 12389, 3073,
  12391, 3075, 12393, 3077, 12400, 3079, 12401, 3081,
  12403, 3083, 12404, 3085, 12406, 3087, 12407, 3089,
  12409, 3091, 12410, 3093, 12412, 3095, 12413, 3097,
  12436, 3099, 12443, 3101, 12444, 3103, 12446, 3105,
  12447, 3107, 12460, 3109, 12462, 3111, 12464, 3113,
  12466, 3115, 12468, 3117, 12470, 3119, 12472, 3121,
  12474, 3123, 12476, 3125, 12478, 3127, 12480, 3129,
  12482, 3131, 12485, 3133, 12487, 3135, 12489, 3137,
  12496, 3139, 12497, 3141, 12499, 3143, 12500, 3145,
  12502, 3147, 12503, 3149, 12505, 3151, 12506, 3153,
  12508, 3155, 12509, 3157, 12532, 3159, 12535, 3161,
  12536, 3163, 12537, 3165, 12538, 3167, 12542, 3169,
  12543, 3171, 12593, 3173, 12594, 3174, 12595, 3175,
  12596, 3176, 12597, 3177, 12598, 3178, 12599, 3179,
  12600, 3180, 12601, 3181, 12602, 3182, 12603, 3183,
  12604, 3184, 12605, 3185, 12606, 3186, 12607, 3187,
  12608, 3188, 12609, 3189, 12610, 3190, 12611, 3191,
  12612, 3192, 12613, 3193, 12614, 3194, 12615, 3195,
  12616, 3196, 12617, 3197, 12618, 3198, 12619, 3199,
  12620, 3200, 12621, 3201, 12622, 3202, 12623, 3203,
  12624, 3204, 12625, 3205, 12626, 3206, 12627, 3207,
  12628, 3208, 12629, 3209, 12630, 3210, 12631, 3211,
  12632, 3212, 12633, 3213, 12634, 3214, 12635, 3215,
  12636, 3216, 12637, 3217, 12638, 3218, 12639, 3219,
  12640, 3220, 12641, 3221, 12642, 3222, 12643, 3223,
  12644, 3224, 12645, 3225, 12646, 3226, 12647, 3227,
  12648, 3228, 12649, 3229, 12650, 3230, 12651, 3231,
  12652, 3232, 12653, 3233, 12654, 3234, 12655, 3235,
  12656, 3236, 12657, 3237, 12658, 3238, 12659, 3239,
  12660, 3240, 12661, 3241, 12662, 3242, 12663, 3243,
  12664, 3244, 12665, 3245, 12666, 3246, 12667, 3247,
  12668, 3248, 12669, 3249, 12670, 3250, 12671, 3251,
  12672, 3252, 12673, 3253, 12674, 3254, 12675, 3255,
  12676, 3256, 12677, 3257, 12678, 3258, 12679, 3259,
  12680, 3260, 12681, 3261, 12682, 3262, 12683, 3263,
  12684, 3264, 12685, 3265, 12686, 3266, 12690, 3267,
  12691, 3268, 12692, 3269, 12693, 3270, 12694, 3271,
  12695, 3272, 12696, 3273, 12697, 3274, 12698, 3275,
  12699, 3276, 12700, 3277, 12701, 3278, 12702, 3279,
  12703, 3280, 12800, 3281, 12801, 3284, 12802, 3287,
  12803, 3290, 12804, 3293, 12805, 3296, 12806, 3299,
  12807, 3302, 12808, 3305, 12809, 3308, 12810, 3311,
  12811, 3314, 12812, 3317, 12813, 3320, 12814, 3323,
  12815, 3327, 12816, 3331, 12817, 3335, 12818, 3339,
  12819, 3343, 12820, 3347, 12821, 3351, 12822, 3355,
  12823, 3359, 12824, 3363, 12825, 3367, 12826, 3371,
  12827, 3375, 12828, 3379, 12832, 3383, 12833, 3386,
  12834, 3389, 12835, 3392, 12836, 3395, 12837, 3398,
  12838, 3401, 12839, 3404, 12840, 3407, 12841, 3410,
  12842, 3413, 12843, 3416, 12844, 3419, 12845, 3422,
  12846, 3425, 12847, 3428, 12848, 3431, 12849, 3434,
  12850, 3437, 12851, 3440, 12852, 3443, 12853, 3446,
  12854, 3449, 12855, 3452, 12856, 3455, 12857, 3458,
  12858, 3461, 12859, 3464, 12860, 3467, 12861, 3470,
  12862, 3473, 12863, 3476, 12864, 3479, 12865, 3482,
  12866, 3485, 12867, 3488, 12881, 3491, 12882, 3493,
  12883, 3495, 12884, 3497, 12885, 3499, 12886, 3501,
  12887, 3503, 12888, 3505, 12889, 3507, 12890, 3509,
  12891, 3511, 12892, 3513, 12893, 3515, 12894, 3517,
  12895, 3519, 12896, 3521, 12897, 3522, 12898, 3523,
  12899, 3524, 12900, 3525, 12901, 3526, 12902, 3527,
  12903, 3528, 12904, 3529, 12905, 3530, 12906, 3531,
  12907, 3532, 12908, 3533, 12909, 3534, 12910, 3535,
  12911, 3537, 12912, 3539, 12913, 3541, 12914, 3543,
  12915, 3545, 12916, 3547, 12917, 3549, 12918, 3551,
  12919, 3553, 12920, 3555, 12921, 3557, 12922, 3559,
  12923, 3561, 12928, 3563, 12929, 3564, 12930, 3565,
  12931, 3566, 12932, 3567, 12933, 3568, 12934, 3569,
  12935, 3570, 12936, 3571, 12937, 3572, 12938, 3573,
  12939, 3574, 12940, 3575, 12941, 3576, 12942, 3577,
  12943, 3578, 12944, 3579, 12945, 3580, 12946, 3581,
  12947, 3582, 12948, 3583, 12949, 3584, 12950, 3585,
  12951, 3586, 12952, 3587, 12953, 3588, 12954, 3589,
  12955, 3590, 12956, 3591, 12957, 3592, 12958, 3593,
  12959, 3594, 12960, 3595, 12961, 3596, 12962, 3597,
  12963, 3598, 12964, 3599, 12965, 3600, 12966, 3601,
  12967, 3602, 12968, 3603, 12969, 3604, 12970, 3605,
  12971, 3606, 12972, 3607, 12973, 3608, 12974, 3609,
  12975, 3610, 12976, 3611, 12977, 3612, 12978, 3614,
  12979, 3616, 12980, 3618, 12981, 3620, 12982, 3622,
  12983, 3624, 12984, 3626, 12985, 3628, 12986, 3630,
  12987, 3632, 12988, 3634, 12989, 3636, 12990, 3638,
  12991, 3640, 12992, 3642, 12993, 3644, 12994, 3646,
  12995, 3648, 12996, 3650, 12997, 3652, 12998, 3654,
  12999, 3656, 13000, 3658, 13001, 3660, 13002, 3663,
  13003, 3666, 13008, 3669, 13009, 3670, 13010, 3671,
  13011, 3672, 13012, 3673, 13013, 3674, 13014, 3675,
  13015, 3676, 13016, 3677, 13017, 3678, 13018, 3679,
  13019, 3680, 13020, 3681, 13021, 3682, 13022, 3683,
  13023, 3684, 13024, 3685, 13025, 3686, 13026, 3687,
  13027, 3688, 13028, 3689, 13029, 3690, 13030, 3691,
  13031, 3692, 13032, 3693, 13033, 3694, 13034, 3695,
  13035, 3696, 13036, 3697, 13037, 3698, 13038, 3699,
  13039, 3700, 13040, 3701, 13041, 3702, 13042, 3703,
  13043, 3704, 13044, 3705, 13045, 3706, 13046, 3707,
  13047, 3708, 13048, 3709, 13049, 3710, 13050, 3711,
  13051, 3712, 13052, 3713, 13053, 3714, 13054, 3715,
  13056, 3716, 13057, 3721, 13058, 3725, 13059, 3730,
  13060, 3733, 13061, 3738, 13062, 3741, 13063, 3744,
  13064, 3750, 13065, 3754, 13066, 3757, 13067, 3760,
  13068, 3763, 13069, 3767, 13070, 3771, 13071, 3775,
  13072, 3779, 13073, 3783, 13074, 3787, 13075, 3791,
  13076, 3797, 13077, 3799, 13078, 3805, 13079, 3811,
  13080, 3816, 13081, 3820, 13082, 3826, 13083, 3832,
  13084, 3836, 13085, 3839, 13086, 3842, 13087, 3846,
  13088, 3850, 13089, 3855, 13090, 3860, 13091, 3863,
  13092, 3866, 13093, 3870, 13094, 3873, 13095, 3876,
  13096, 3878, 13097, 3880, 13098, 3883, 13099, 3886,
  13100, 3892, 13101, 3896, 13102, 3901, 13103, 3907,
  13104, 3911, 13105, 3914, 13106, 3917, 13107, 3923,
  13108, 3927, 13109, 3933, 13110, 3936, 13111, 3941,
  13112, 3944, 13113, 3948, 13114, 3951, 13115, 3955,
  13116, 3960, 13117, 3964, 13118, 3969, 13119, 3973,
  13120, 3975, 13121, 3980, 13122, 3983, 13123, 3986,
  13124, 3990, 13125, 3993, 13126, 3996, 13127, 3999,
  13128, 4004, 13129, 4008, 13130, 4010, 13131, 4016,
  13132, 4019, 13133, 4024, 13134, 4028, 13135, 4032,
  13136, 4035, 13137, 4038, 13138, 4042, 13139, 4044,
  13140, 4048, 13141, 4053, 13142, 4055, 13143, 4061,
  13144, 4064, 13145, 4066, 13146, 4068, 13147, 4070,
  13148, 4072, 13149, 4074, 13150, 4076, 13151, 4078,
  13152, 4080, 13153, 4082, 13154, 4084, 13155, 4087,
  13156, 4090, 13157, 4093, 13158, 4096, 13159, 4099,
  13160, 4102, 13161, 4105, 13162, 4108, 13163, 4111,
  13164, 4114, 13165, 4117, 13166, 4120, 13167, 4123,
  13168, 4126, 13169, 4129, 13170, 4132, 13171, 4134,
  13172, 4136, 13173, 4139, 13174, 4141, 13179, 4143,
  13180, 4145, 13181, 4147, 13182, 4149, 13183, 4151,
  13184, 4155, 13185, 4157, 13186, 4159, 13187, 4161,
  13188, 4163, 13189, 4165, 13190, 4167, 13191, 4169,
  13192, 4171, 13193, 4174, 13194, 4178, 13195, 4180,
  13196, 4182, 13197, 4184, 13198, 4186, 13199, 4188,
  13200, 4190, 13201, 4192, 13202, 4195, 13203, 4198,
  13204, 4201, 13205, 4204, 13206, 4206, 13207, 4208,
  13208, 4210, 13209, 4212, 13210, 4214, 13211, 4216,
  13212, 4218, 13213, 4220, 13214, 4222, 13215, 4224,
  13216, 4227, 13217, 4230, 13218, 4232, 13219, 4235,
  13220, 4238, 13221, 4241, 13222, 4243, 13223, 4246,
  13224, 4249, 13225, 4253, 13226, 4255, 13227, 4258,
  13228, 4261, 13229, 4264, 13230, 4267, 13231, 4272,
  13232, 4278, 13233, 4280, 13234, 4282, 13235, 4284,
  13236, 4286, 13237, 4288, 13238, 4290, 13239, 4292,
  13240, 4294, 13241, 4296, 13242, 4298, 13243, 4300,
  13244, 4302, 13245, 4304, 13246, 4306, 13247, 4308,
  13248, 4310, 13249, 4312, 13250, 4314, 13251, 4318,
  13252, 4320, 13253, 4322, 13254, 4324, 13255, 4328,
  13256, 4331, 13257, 4333, 13258, 4335, 13259, 4337,
  13260, 4339, 13261, 4341, 13262, 4343, 13263, 4345,
  13264, 4347, 13265, 4349, 13266, 4351, 13267, 4354,
  13268, 4356, 13269, 4358, 13270, 4361, 13271, 4364,
  13272, 4366, 13273, 4370, 13274, 4373, 13275, 4375,
  13276, 4377, 13277, 4379, 13280, 4381, 13281, 4383,
  13282, 4385, 13283, 4387, 13284, 4389, 13285, 4391,
  13286, 4393, 13287, 4395, 13288, 4397, 13289, 4399,
  13290, 4402, 13291, 4405, 13292, 4408, 13293, 4411,
  13294, 4414, 13295, 4417, 13296, 4420, 13297, 4423,
  13298, 4426, 13299, 4429, 13300, 4432, 13301, 4435,
  13302, 4438, 13303, 4441, 13304, 4444, 13305, 4447,
  13306, 4450, 13307, 4453, 13308, 4456, 13309, 4459,
  13310, 4462, 63746, 4465, 63747, 4466, 63748, 4467,
  63749, 4468, 63750, 4469, 63751, 4470, 63752, 4471,
  63753, 4472, 63754, 4473, 63755, 4474, 63756, 4475,
  63757, 4476, 63758, 4477, 63759, 4478, 63760, 4479,
  63761, 4480, 63762, 4481, 63763, 4482, 63764, 4483,
  63765, 4484, 63766, 4485, 63767, 4486, 63768, 4487,
  63769, 4488, 63770, 4489, 63771, 4490, 63772, 4491,
  63773, 4492, 63774, 4493, 63775, 4494, 63776, 4495,
  63777, 4496, 63778, 4497, 63779, 4498, 63780, 4499,
  63781, 4500, 63782, 4501, 63783, 4502, 63784, 4503,
  63785, 4504, 63786, 4505, 63787, 4506, 63788, 4507,
  63789, 4508, 63790, 4509, 63791, 4510, 63792, 4511,
  63793, 4512, 63794, 4513, 63795, 4514, 63796, 4515,
  63797, 4516, 63798, 4517, 63799, 4518, 63800, 4519,
  63801, 4520, 63802, 4521, 63803, 4522, 63804, 4523,
  63805, 4524, 63806, 4525, 63807, 4526, 63808, 4527,
  63809, 4528, 63810, 4529, 63811, 4530, 63812, 4531,
  63813, 4532, 63814, 4533, 63815, 4534, 63816, 4535,
  63817, 4536, 63818, 4537, 63819, 4538, 63820, 4539,
  63821, 4540, 63822, 4541, 63823, 4542, 63824, 4543,
  63825, 4544, 63826, 4545, 63827, 4546, 63828, 4547,
  63829, 4548, 63830, 4549, 63831, 4550, 63832, 4551,
  63833, 4552, 63834, 4553, 63835, 4554, 63836, 4555,
  63837, 4556, 63838, 4557, 63839, 4558, 63840, 4559,
  63841, 4560, 63842, 4561, 63843, 4562, 63844, 4563,
  63845, 4564, 63846, 4565, 63847, 4566, 63848, 4567,
  63849, 4568, 63850, 4569, 63851, 4570, 63852, 4571,
  63853, 4572, 63854, 4573, 63855, 4574, 63856, 4575,
  63857, 4576, 63858, 4577, 63859, 4578, 63860, 4579,
  63861, 4580, 63862, 4581, 63863, 4582, 63864, 4583,
  63865, 4584, 63866, 4585, 63867, 4586, 63868, 4587,
  63869, 4588, 63870, 4589, 63871, 4590, 63872, 4591,
  63873, 4592, 63874, 4593, 63875, 4594, 63876, 4595,
  63877, 4596, 63878, 4597, 63879, 4598, 63880, 4599,
  63881, 4600, 63882, 4601, 63883, 4602, 63884, 4603,
  63885, 4604, 63886, 4605, 63887, 4606, 63888, 4607,
  63889, 4608, 63890, 4609, 63891, 4610, 63892, 4611,
  63893, 4612, 63894, 4613, 63895, 4614, 63896, 4615,
  63897, 4616, 63898, 4617, 63899, 4618, 63900, 4619,
  63901, 4620, 63902, 4621, 63903, 4622, 63904, 4623,
  63905, 4624, 63906, 4625, 63907, 4626, 63908, 4627,
  63909, 4628, 63910, 4629, 63911, 4630, 63912, 4631,
  63913, 4632, 63914, 4633, 63915, 4634, 63916, 4635,
  63917, 4636, 63918, 4637, 63919, 4638, 63920, 4639,
  63921, 4640, 63922, 4641, 63923, 4642, 63924, 4643,
  63925, 4644, 63926, 4645, 63927, 4646, 63928, 4647,
  63929, 4648, 63930, 4649, 63931, 4650, 63932, 4651,
  63933, 4652, 63934, 4653, 63935, 4654, 63936, 4655,
  63937, 4656, 63938, 4657, 63939, 4658, 63940, 4659,
  63941, 4660, 63942, 4661, 63943, 4662, 63944, 4663,
  63945, 4664, 63946, 4665, 63947, 4666, 63948, 4667,
  63949, 4668, 63950, 4669, 63951, 4670, 63952, 4671,
  63953, 4672, 63954, 4673, 63955, 4674, 63956, 4675,
  63957, 4676, 63958, 4677, 63959, 4678, 63960, 4679,
  63961, 4680, 63962, 4681, 63963, 4682, 63964, 4683,
  63965, 4684, 63966, 4685, 63967, 4686, 63968, 4687,
  63969, 4688, 63970, 4689, 63971, 4690, 63972, 4691,
  63973, 4692, 63974, 4693, 63975, 4694, 63976, 4695,
  63977, 4696, 63978, 4697, 63979, 4698, 63980, 4699,
  63981, 4700, 63982, 4701, 63983, 4702, 63984, 4703,
  63985, 4704, 63986, 4705, 63987, 4706, 63988, 4707,
  63989, 4708, 63990, 4709, 63991, 4710, 63992, 4711,
  63993, 4712, 63994, 4713, 63995, 4714, 63996, 4715,
  63997, 4716, 63998, 4717, 63999, 4718, 64000, 4719,
  64001, 4720, 64002, 4721, 64003, 4722, 64004, 4723,
  64005, 4724, 64006, 4725, 64007, 4726, 64008, 4727,
  64009, 4728, 64010, 4729, 64011, 4730, 64012, 4731,
  64013, 4732, 64016, 4733, 64018, 4734, 64021, 4735,
  64022, 4736, 64023, 4737, 64024, 4738, 64025, 4739,
  64026, 4740, 64027, 4741, 64028, 4742, 64029, 4743,
  64030, 4744, 64032, 4745, 64034, 4746, 64037, 4747,
  64038, 4748, 64042, 4749, 64043, 4750, 64044, 4751,
  64045, 4752, 64048, 4753, 64049, 4754, 64050, 4755,
  64051, 4756, 64052, 4757, 64053, 4758, 64054, 4759,
  64055, 4760, 64056, 4761, 64057, 4762, 64058, 4763,
  64059, 4764, 64060, 4765, 64061, 4766, 64062, 4767,
  64063, 4768, 64064, 4769, 64065, 4770, 64066, 4771,
  64067, 4772, 64068, 4773, 64069, 4774, 64070, 4775,
  64071, 4776, 64072, 4777, 64073, 4778, 64074, 4779,
  64075, 4780, 64076, 4781, 64077, 4782, 64078, 4783,
  64079, 4784, 64080, 4785, 64081, 4786, 64082, 4787,
  64083, 4788, 64084, 4789, 64085, 4790, 64086, 4791,
  64087, 4792, 64088, 4793, 64089, 4794, 64090, 4795,
  64091, 4796, 64092, 4797, 64093, 4798, 64094, 4799,
  64095, 4800, 64096, 4801, 64097, 4802, 64098, 4803,
  64099, 4804, 64100, 4805, 64101, 4806, 64102, 4807,
  64103, 4808, 64104, 4809, 64105, 4810, 64106, 4811,
  64256, 4812, 64257, 4814, 64258, 4816, 64259, 4818,
  64260, 4821, 64261, 4824, 64262, 4826, 64275, 4828,
  64276, 4830, 64277, 4832, 64278, 4834, 64279, 4836,
  64285, 4838, 64287, 4840, 64288, 4842, 64289, 4843,
  64290, 4844, 64291, 4845, 64292, 4846, 64293, 4847,
  64294, 4848, 64295, 4849, 64296, 4850, 64297, 4851,
  64298, 4852, 64299, 4854, 64300, 4856, 64301, 4859,
  64302, 4862, 64303, 4864, 64304, 4866, 64305, 4868,
  64306, 4870, 64307, 4872, 64308, 4874, 64309, 4876,
  64310, 4878, 64312, 4880, 64313, 4882, 64314, 4884,
  64315, 4886, 64316, 4888, 64318, 4890, 64320, 4892,
  64321, 4894, 64323, 4896, 64324, 4898, 64326, 4900,
  64327, 4902, 64328, 4904, 64329, 4906, 64330, 4908,
  64331, 4910, 64332, 4912, 64333, 4914, 64334, 4916,
  64335, 4918, 64336, 4920, 64337, 4921, 64338, 4922,
  64339, 4923, 64340, 4924, 64341, 4925, 64342, 4926,
  64343, 4927, 64344, 4928, 64345, 4929, 64346, 4930,
  64347, 4931, 64348, 4932, 64349, 4933, 64350, 4934,
  64351, 4935, 64352, 4936, 64353, 4937, 64354, 4938,
  64355, 4939, 64356, 4940, 64357, 4941, 64358, 4942,
  64359, 4943, 64360, 4944, 64361, 4945, 64362, 4946,
  64363, 4947, 64364, 4948, 64365, 4949, 64366, 4950,
  64367, 4951, 64368, 4952, 64369, 4953, 64370, 4954,
  64371, 4955, 64372, 4956, 64373, 4957, 64374, 4958,
  64375, 4959, 64376, 4960, 64377, 4961, 64378, 4962,
  64379, 4963, 64380, 4964, 64381, 4965, 64382, 4966,
  64383, 4967, 64384, 4968, 64385, 4969, 64386, 4970,
  64387, 4971, 64388, 4972, 64389, 4973, 64390, 4974,
  64391, 4975, 64392, 4976, 64393, 4977, 64394, 4978,
  64395, 4979, 64396, 4980, 64397, 4981, 64398, 4982,
  64399, 4983, 64400, 4984, 64401, 4985, 64402, 4986,
  64403, 4987, 64404, 4988, 64405, 4989, 64406, 4990,
  64407, 4991, 64408, 4992, 64409, 4993, 64410, 4994,
  64411, 4995, 64412, 4996, 64413, 4997, 64414, 4998,
  64415, 4999, 64416, 5000, 64417, 5001, 64418, 5002,
  64419, 5003, 64420, 5004, 64421, 5006, 64422, 5008,
  64423, 5009, 64424, 5010, 64425, 5011, 64426, 5012,
  64427, 5013, 64428, 5014, 64429, 5015, 64430, 5016,
  64431, 5017, 64432, 5018, 64433, 5020, 64467, 5022,
  64468, 5023, 64469, 5024, 64470, 5025, 64471, 5026,
  64472, 5027, 64473, 5028, 64474, 5029, 64475, 5030,
  64476, 5031, 64477, 5032, 64478, 5034, 64479, 5035,
  64480, 5036, 64481, 5037, 64482, 5038, 64483, 5039,
  64484, 5040, 64485, 5041, 64486, 5042, 64487, 5043,
  64488, 5044, 64489, 5045, 64490, 5046, 64491, 5049,
  64492, 5052, 64493, 5055, 64494, 5058, 64495, 5061,
  64496, 5064, 64497, 5067, 64498, 5070, 64499, 5073,
  64500, 5076, 64501, 5079, 64502, 5082, 64503, 5085,
  64504, 5088, 64505, 5091, 64506, 5094, 64507, 5097,
  64508, 5100, 64509, 5101, 64510, 5102, 64511, 5103,
  64512, 5104, 64513, 5107, 64514, 5110, 64515, 5113,
  64516, 5116, 64517, 5119, 64518, 5121, 64519, 5123,
  64520, 5125, 64521, 5127, 64522, 5129, 64523, 5131,
  64524, 5133, 64525, 5135, 64526, 5137, 64527, 5139,
  64528, 5141, 64529, 5143, 64530, 5145, 64531, 5147,
  64532, 5149, 64533, 5151, 64534, 5153, 64535, 5155,
  64536, 5157, 64537, 5159, 64538, 5161, 64539, 5163,
  64540, 5165, 64541, 5167, 64542, 5169, 64543, 5171,
  64544, 5173, 64545, 5175, 64546, 5177, 64547, 5179,
  64548, 5181, 64549, 5183, 64550, 5185, 64551, 5187,
  64552, 5189, 64553, 5191, 64554, 5193, 64555, 5195,
  64556, 5197, 64557, 5199, 64558, 5201, 64559, 5203,
  64560, 5205, 64561, 5207, 64562, 5209, 64563, 5211,
  64564, 5213, 64565, 5215, 64566, 5217, 64567, 5219,
  64568, 5221, 64569, 5223, 64570, 5225, 64571, 5227,
  64572, 5229, 64573, 5231, 64574, 5233, 64575, 5235,
  64576, 5237, 64577, 5239, 64578, 5241, 64579, 5243,
  64580, 5245, 64581, 5247, 64582, 5249, 64583, 5251,
  64584, 5253, 64585, 5255, 64586, 5257, 64587, 5259,
  64588, 5261, 64589, 5263, 64590, 5265, 64591, 5267,
  64592, 5269, 64593, 5271, 64594, 5273, 64595, 5275,
  64596, 5277, 64597, 5279, 64598, 5281, 64599, 5283,
  64600, 5285, 64601, 5287, 64602, 5289, 64603, 5291,
  64604, 5293, 64605, 5295, 64606, 5297, 64607, 5300,
  64608, 5303, 64609, 5306, 64610, 5309, 64611, 5312,
  64612, 5315, 64613, 5318, 64614, 5321, 64615, 5324,
  64616, 5327, 64617, 5330, 64618, 5333, 64619, 5335,
  64620, 5337, 64621, 5339, 64622, 5341, 64623, 5343,
  64624, 5345, 64625, 5347, 64626, 5349, 64627, 5351,
  64628, 5353, 64629, 5355, 64630, 5357, 64631, 5359,
  64632, 5361, 64633, 5363, 64634, 5365, 64635, 5367,
  64636, 5369, 64637, 5371, 64638, 5373, 64639, 5375,
  64640, 5377, 64641, 5379, 64642, 5381, 64643, 5383,
  64644, 5385, 64645, 5387, 64646, 5389, 64647, 5391,
  64648, 5393, 64649, 5395, 64650, 5397, 64651, 5399,
  64652, 5401, 64653, 5403, 64654, 5405, 64655, 5407,
  64656, 5409, 64657, 5411, 64658, 5413, 64659, 5415,
  64660, 5417, 64661, 5419, 64662, 5421, 64663, 5423,
  64664, 5426, 64665, 5429, 64666, 5432, 64667, 5435,
  64668, 5438, 64669, 5440, 64670, 5442, 64671, 5444,
  64672, 5446, 64673, 5448, 64674, 5450, 64675, 5452,
  64676, 5454, 64677, 5456, 64678, 5458, 64679, 5460,
  64680, 5462, 64681, 5464, 64682, 5466, 64683, 5468,
  64684, 5470, 64685, 5472, 64686, 5474, 64687, 5476,
  64688, 5478, 64689, 5480, 64690, 5482, 64691, 5484,
  64692, 5486, 64693, 5488, 64694, 5490, 64695, 5492,
  64696, 5494, 64697, 5496, 64698, 5498, 64699, 5500,
  64700, 5502, 64701, 5504, 64702, 5506, 64703, 5508,
  64704, 5510, 64705, 5512, 64706, 5514, 64707, 5516,
  64708, 5518, 64709, 5520, 64710, 5522, 64711, 5524,
  64712, 5526, 64713, 5528, 64714, 5530, 64715, 5532,
  64716, 5534, 64717, 5536, 64718, 5538, 64719, 5540,
  64720, 5542, 64721, 5544, 64722, 5546, 64723, 5548,
  64724, 5550, 64725, 5552, 64726, 5554, 64727, 5556,
  64728, 5558, 64729, 5560, 64730, 5562, 64731, 5564,
  64732, 5566, 64733, 5568, 64734, 5570, 64735, 5572,
  64736, 5575, 64737, 5578, 64738, 5580, 64739, 5582,
  64740, 5584, 64741, 5586, 64742, 5588, 64743, 5590,
  64744, 5592, 64745, 5594, 64746, 5596, 64747, 5598,
  64748, 5600, 64749, 5602, 64750, 5604, 64751, 5606,
  64752, 5608, 64753, 5610, 64754, 5612, 64755, 5615,
  64756, 5618, 64757, 5621, 64758, 5623, 64759, 5625,
  64760, 5627, 64761, 5629, 64762, 5631, 64763, 5633,
  64764, 5635, 64765, 5637, 64766, 5639, 64767, 5641,
  64768, 5643, 64769, 5645, 64770, 5647, 64771, 5649,
  64772, 5651, 64773, 5653, 64774, 5655, 64775, 5657,
  64776, 5659, 64777, 5661, 64778, 5663, 64779, 5665,
  64780, 5667, 64781, 5669, 64782, 5671, 64783, 5673,
  64784, 5675, 64785, 5677, 64786, 5679, 64787, 5681,
  64788, 5683, 64789, 5685, 64790, 5687, 64791, 5689,
  64792, 5691, 64793, 5693, 64794, 5695, 64795, 5697,
  64796, 5699, 64797, 5701, 64798, 5703, 64799, 5705,
  64800, 5707, 64801, 5709, 64802, 5711, 64803, 5713,
  64804, 5715, 64805, 5717, 64806, 5719, 64807, 5721,
  64808, 5723, 64809, 5725, 64810, 5727, 64811, 5729,
  64812, 5731, 64813, 5733, 64814, 5735, 64815, 5737,
  64816, 5739, 64817, 5741, 64818, 5743, 64819, 5745,
  64820, 5747, 64821, 5749, 64822, 5751, 64823, 5753,
  64824, 5755, 64825, 5757, 64826, 5759, 64827, 5761,
  64828, 5763, 64829, 5765, 64848, 5767, 64849, 5770,
  64850, 5773, 64851, 5776, 64852, 5779, 64853, 5782,
  64854, 5785, 64855, 5788, 64856, 5791, 64857, 5794,
  64858, 5797, 64859, 5800, 64860, 5803, 64861, 5806,
  64862, 5809, 64863, 5812, 64864, 5815, 64865, 5818,
  64866, 5821, 64867, 5824, 64868, 5827, 64869, 5830,
  64870, 5833, 64871, 5836, 64872, 5839, 64873, 5842,
  64874, 5845, 64875, 5848, 64876, 5851, 64877, 5854,
  64878, 5857, 64879, 5860, 64880, 5863, 64881, 5866,
  64882, 5869, 64883, 5872, 64884, 5875, 64885, 5878,
  64886, 5881, 64887, 5884, 64888, 5887, 64889, 5890,
  64890, 5893, 64891, 5896, 64892, 5899, 64893, 5902,
  64894, 5905, 64895, 5908, 64896, 5911, 64897, 5914,
  64898, 5917, 64899, 5920, 64900, 5923, 64901, 5926,
  64902, 5929, 64903, 5932, 64904, 5935, 64905, 5938,
  64906, 5941, 64907, 5944, 64908, 5947, 64909, 5950,
  64910, 5953, 64911, 5956, 64914, 5959, 64915, 5962,
  64916, 5965, 64917, 5968, 64918, 5971, 64919, 5974,
  64920, 5977, 64921, 5980, 64922, 5983, 64923, 5986,
  64924, 5989, 64925, 5992, 64926, 5995, 64927, 5998,
  64928, 6001, 64929, 6004, 64930, 6007, 64931, 6010,
  64932, 6013, 64933, 6016, 64934, 6019, 64935, 6022,
  64936, 6025, 64937, 6028, 64938, 6031, 64939, 6034,
  64940, 6037, 64941, 6040, 64942, 6043, 64943, 6046,
  64944, 6049, 64945, 6052, 64946, 6055, 64947, 6058,
  64948, 6061, 64949, 6064, 64950, 6067, 64951, 6070,
  64952, 6073, 64953, 6076, 64954, 6079, 64955, 6082,
  64956, 6085, 64957, 6088, 64958, 6091, 64959, 6094,
  64960, 6097, 64961, 6100, 64962, 6103, 64963, 6106,
  64964, 6109, 64965, 6112, 64966, 6115, 64967, 6118,
  65008, 6121, 65009, 6124, 65010, 6127, 65011, 6131,
  65012, 6135, 65013, 6139, 65014, 6143, 65015, 6147,
  65016, 6151, 65017, 6155, 65018, 6158, 65019, 6176,
  65020, 6184, 65072, 6188, 65073, 6190, 65074, 6191,
  65075, 6192, 65076, 6193, 65077, 6194, 65078, 6195,
  65079, 6196, 65080, 6197, 65081, 6198, 65082, 6199,
  65083, 6200, 65084, 6201, 65085, 6202, 65086, 6203,
  65087, 6204, 65088, 6205, 65089, 6206, 65090, 6207,
  65091, 6208, 65092, 6209, 65097, 6210, 65098, 6212,
  65099, 6214, 65100, 6216, 65101, 6218, 65102, 6219,
  65103, 6220, 65104, 6221, 65105, 6222, 65106, 6223,
  65108, 6224, 65109, 6225, 65110, 6226, 65111, 6227,
  65112, 6228, 65113, 6229, 65114, 6230, 65115, 6231,
  65116, 6232, 65117, 6233, 65118, 6234, 65119, 6235,
  65120, 6236, 65121, 6237, 65122, 6238, 65123, 6239,
  65124, 6240, 65125, 6241, 65126, 6242, 65128, 6243,
  65129, 6244, 65130, 6245, 65131, 6246, 65136, 6247,
  65137, 6249, 65138, 6251, 65140, 6253, 65142, 6255,
  65143, 6257, 65144, 6259, 65145, 6261, 65146, 6263,
  65147, 6265, 65148, 6267, 65149, 6269, 65150, 6271,
  65151, 6273, 65152, 6275, 65153, 6276, 65154, 6278,
  65155, 6280, 65156, 6282, 65157, 6284, 65158, 6286,
  65159, 6288, 65160, 6290, 65161, 6292, 65162, 6294,
  65163, 6296, 65164, 6298, 65165, 6300, 65166, 6301,
  65167, 6302, 65168, 6303, 65169, 6304, 65170, 6305,
  65171, 6306, 65172, 6307, 65173, 6308, 65174, 6309,
  65175, 6310, 65176, 6311, 65177, 6312, 65178, 6313,
  65179, 6314, 65180, 6315, 65181, 6316, 65182, 6317,
  65183, 6318, 65184, 6319, 65185, 6320, 65186, 6321,
  65187, 6322, 65188, 6323, 65189, 6324, 65190, 6325,
  65191, 6326, 65192, 6327, 65193, 6328, 65194, 6329,
  65195, 6330, 65196, 6331, 65197, 6332, 65198, 6333,
  65199, 6334, 65200, 6335, 65201, 6336, 65202, 6337,
  65203, 6338, 65204, 6339, 65205, 6340, 65206, 6341,
  65207, 6342, 65208, 6343, 65209, 6344, 65210, 6345,
  65211, 6346, 65212, 6347, 65213, 6348, 65214, 6349,
  65215, 6350, 65216, 6351, 65217, 6352, 65218, 6353,
  65219, 6354, 65220, 6355, 65221, 6356, 65222, 6357,
  65223, 6358, 65224, 6359, 65225, 6360, 65226, 6361,
  65227, 6362, 65228, 6363, 65229, 6364, 65230, 6365,
  65231, 6366, 65232, 6367, 65233, 6368, 65234, 6369,
  65235, 6370, 65236, 6371, 65237, 6372, 65238, 6373,
  65239, 6374, 65240, 6375, 65241, 6376, 65242, 6377,
  65243, 6378, 65244, 6379, 65245, 6380, 65246, 6381,
  65247, 6382, 65248, 6383, 65249, 6384, 65250, 6385,
  65251, 6386, 65252, 6387, 65253, 6388, 65254, 6389,
  65255, 6390, 65256, 6391, 65257, 6392, 65258, 6393,
  65259, 6394, 65260, 6395, 65261, 6396, 65262, 6397,
  65263, 6398, 65264, 6399, 65265, 6400, 65266, 6401,
  65267, 6402, 65268, 6403, 65269, 6404, 65270, 6407,
  65271, 6410, 65272, 6413, 65273, 6416, 65274, 6419,
  65275, 6422, 65276, 6424, 65281, 6426, 65282, 6427,
  65283, 6428, 65284, 6429, 65285, 6430, 65286, 6431,
  65287, 6432, 65288, 6433, 65289, 6434, 65290, 6435,
  65291, 6436, 65292, 6437, 65293, 6438, 65294, 6439,
  65295, 6440, 65296, 6441, 65297, 6442, 65298, 6443,
  65299, 6444, 65300, 6445, 65301, 6446, 65302, 6447,
  65303, 6448, 65304, 6449, 65305, 6450, 65306, 6451,
  65307, 6452, 65308, 6453, 65309, 6454, 65310, 6455,
  65311, 6456, 65312, 6457, 65313, 6458, 65314, 6459,
  65315, 6460, 65316, 6461, 65317, 6462, 65318, 6463,
  65319, 6464, 65320, 6465, 65321, 6466, 65322, 6467,
  65323, 6468, 65324, 6469, 65325, 6470, 65326, 6471,
  65327, 6472, 65328, 6473, 65329, 6474, 65330, 6475,
  65331, 6476, 65332, 6477, 65333, 6478, 65334, 6479,
  65335, 6480, 65336, 6481, 65337, 6482, 65338, 6483,
  65339, 6484, 65340, 6485, 65341, 6486, 65342, 6487,
  65343, 6488, 65344, 6489, 65345, 6490, 65346, 6491,
  65347, 6492, 65348, 6493, 65349, 6494, 65350, 6495,
  65351, 6496, 65352, 6497, 65353, 6498, 65354, 6499,
  65355, 6500, 65356, 6501, 65357, 6502, 65358, 6503,
  65359, 6504, 65360, 6505, 65361, 6506, 65362, 6507,
  65363, 6508, 65364, 6509, 65365, 6510, 65366, 6511,
  65367, 6512, 65368, 6513, 65369, 6514, 65370, 6515,
  65371, 6516, 65372, 6517, 65373, 6518, 65374, 6519,
  65375, 6520, 65376, 6521, 65377, 6522, 65378, 6523,
  65379, 6524, 65380, 6525, 65381, 6526, 65382, 6527,
  65383, 6528, 65384, 6529, 65385, 6530, 65386, 6531,
  65387, 6532, 65388, 6533, 65389, 6534, 65390, 6535,
  65391, 6536, 65392, 6537, 65393, 6538, 65394, 6539,
  65395, 6540, 65396, 6541, 65397, 6542, 65398, 6543,
  65399, 6544, 65400, 6545, 65401, 6546, 65402, 6547,
  65403, 6548, 65404, 6549, 65405, 6550, 65406, 6551,
  65407, 6552, 65408, 6553, 65409, 6554, 65410, 6555,
  65411, 6556, 65412, 6557, 65413, 6558, 65414, 6559,
  65415, 6560, 65416, 6561, 65417, 6562, 65418, 6563,
  65419, 6564, 65420, 6565, 65421, 6566, 65422, 6567,
  65423, 6568, 65424, 6569, 65425, 6570, 65426, 6571,
  65427, 6572, 65428, 6573, 65429, 6574, 65430, 6575,
  65431, 6576, 65432, 6577, 65433, 6578, 65434, 6579,
  65435, 6580, 65436, 6581, 65437, 6582, 65438, 6583,
  65439, 6584, 65440, 6585, 65441, 6586, 65442, 6587,
  65443, 6588, 65444, 6589, 65445, 6590, 65446, 6591,
  65447, 6592, 65448, 6593, 65449, 6594, 65450, 6595,
  65451, 6596, 65452, 6597, 65453, 6598, 65454, 6599,
  65455, 6600, 65456, 6601, 65457, 6602, 65458, 6603,
  65459, 6604, 65460, 6605, 65461, 6606, 65462, 6607,
  65463, 6608, 65464, 6609, 65465, 6610, 65466, 6611,
  65467, 6612, 65468, 6613, 65469, 6614, 65470, 6615,
  65474, 6616, 65475, 6617, 65476, 6618, 65477, 6619,
  65478, 6620, 65479, 6621, 65482, 6622, 65483, 6623,
  65484, 6624, 65485, 6625, 65486, 6626, 65487, 6627,
  65490, 6628, 65491, 6629, 65492, 6630, 65493, 6631,
  65494, 6632, 65495, 6633, 65498, 6634, 65499, 6635,
  65500, 6636, 65504, 6637, 65505, 6638, 65506, 6639,
  65507, 6640, 65508, 6642, 65509, 6643, 65510, 6644,
  65512, 6645, 65513, 6646, 65514, 6647, 65515, 6648,
  65516, 6649, 65517, 6650, 65518, 6651, 119134, 6652,
  119135, 6654, 119136, 6656, 119137, 6659, 119138, 6662,
  119139, 6665, 119140, 6668, 119227, 6671, 119228, 6673,
  119229, 6675, 119230, 6678, 119231, 6681, 119232, 6684,
  119808, 6687, 119809, 6688, 119810, 6689, 119811, 6690,
  119812, 6691, 119813, 6692, 119814, 6693, 119815, 6694,
  119816, 6695, 119817, 6696, 119818, 6697, 119819, 6698,
  119820, 6699, 119821, 6700, 119822, 6701, 119823, 6702,
  119824, 6703, 119825, 6704, 119826, 6705, 119827, 6706,
  119828, 6707, 119829, 6708, 119830, 6709, 119831, 6710,
  119832, 6711, 119833, 6712, 119834, 6713, 119835, 6714,
  119836, 6715, 119837, 6716, 119838, 6717, 119839, 6718,
  119840, 6719, 119841, 6720, 119842, 6721, 119843, 6722,
  119844, 6723, 119845, 6724, 119846, 6725, 119847, 6726,
  119848, 6727, 119849, 6728, 119850, 6729, 119851, 6730,
  119852, 6731, 119853, 6732, 119854, 6733, 119855, 6734,
  119856, 6735, 119857, 6736, 119858, 6737, 119859, 6738,
  119860, 6739, 119861, 6740, 119862, 6741, 119863, 6742,
  119864, 6743, 119865, 6744, 119866, 6745, 119867, 6746,
  119868, 6747, 119869, 6748, 119870, 6749, 119871, 6750,
  119872, 6751, 119873, 6752, 119874, 6753, 119875, 6754,
  119876, 6755, 119877, 6756, 119878, 6757, 119879, 6758,
  119880, 6759, 119881, 6760, 119882, 6761, 119883, 6762,
  119884, 6763, 119885, 6764, 119886, 6765, 119887, 6766,
  119888, 6767, 119889, 6768, 119890, 6769, 119891, 6770,
  119892, 6771, 119894, 6772, 119895, 6773, 119896, 6774,
  119897, 6775, 119898, 6776, 119899, 6777, 119900, 6778,
  119901, 6779, 119902, 6780, 119903, 6781, 119904, 6782,
  119905, 6783, 119906, 6784, 119907, 6785, 119908, 6786,
  119909, 6787, 119910, 6788, 119911, 6789, 119912, 6790,
  119913, 6791, 119914, 6792, 119915, 6793, 119916, 6794,
  119917, 6795, 119918, 6796, 119919, 6797, 119920, 6798,
  119921, 6799, 119922, 6800, 119923, 6801, 119924, 6802,
  119925, 6803, 119926, 6804, 119927, 6805, 119928, 6806,
  119929, 6807, 119930, 6808, 119931, 6809, 119932, 6810,
  119933, 6811, 119934, 6812, 119935, 6813, 119936, 6814,
  119937, 6815, 119938, 6816, 119939, 6817, 119940, 6818,
  119941, 6819, 119942, 6820, 119943, 6821, 119944, 6822,
  119945, 6823, 119946, 6824, 119947, 6825, 119948, 6826,
  119949, 6827, 119950, 6828, 119951, 6829, 119952, 6830,
  119953, 6831, 119954, 6832, 119955, 6833, 119956, 6834,
  119957, 6835, 119958, 6836, 119959, 6837, 119960, 6838,
  119961, 6839, 119962, 6840, 119963, 6841, 119964, 6842,
  119966, 6843, 119967, 6844, 119970, 6845, 119973, 6846,
  119974, 6847, 119977, 6848, 119978, 6849, 119979, 6850,
  119980, 6851, 119982, 6852, 119983, 6853, 119984, 6854,
  119985, 6855, 119986, 6856, 119987, 6857, 119988, 6858,
  119989, 6859, 119990, 6860, 119991, 6861, 119992, 6862,
  119993, 6863, 119995, 6864, 119997, 6865, 119998, 6866,
  119999, 6867, 120000, 6868, 120002, 6869, 120003, 6870,
  120005, 6871, 120006, 6872, 120007, 6873, 120008, 6874,
  120009, 6875, 120010, 6876, 120011, 6877, 120012, 6878,
  120013, 6879, 120014, 6880, 120015, 6881, 120016, 6882,
  120017, 6883, 120018, 6884, 120019, 6885, 120020, 6886,
  120021, 6887, 120022, 6888, 120023, 6889, 120024, 6890,
  120025, 6891, 120026, 6892, 120027, 6893, 120028, 6894,
  120029, 6895, 120030, 6896, 120031, 6897, 120032, 6898,
  120033, 6899, 120034, 6900, 120035, 6901, 120036, 6902,
  120037, 6903, 120038, 6904, 120039, 6905, 120040, 6906,
  120041, 6907, 120042, 6908, 120043, 6909, 120044, 6910,
  120045, 6911, 120046, 6912, 120047, 6913, 120048, 6914,
  120049, 6915, 120050, 6916, 120051, 6917, 120052, 6918,
  120053, 6919, 120054, 6920, 120055, 6921, 120056, 6922,
  120057, 6923, 120058, 6924, 120059, 6925, 120060, 6926,
  120061, 6927, 120062, 6928, 120063, 6929, 120064, 6930,
  120065, 6931, 120066, 6932, 120067, 6933, 120068, 6934,
  120069, 6935, 120071, 6936, 120072, 6937, 120073, 6938,
  120074, 6939, 120077, 6940, 120078, 6941, 120079, 6942,
  120080, 6943, 120081, 6944, 120082, 6945, 120083, 6946,
  120084, 6947, 120086, 6948, 120087, 6949, 120088, 6950,
  120089, 6951, 120090, 6952, 120091, 6953, 120092, 6954,
  120094, 6955, 120095, 6956, 120096, 6957, 120097, 6958,
  120098, 6959, 120099, 6960, 120100, 6961, 120101, 6962,
  120102, 6963, 120103, 6964, 120104, 6965, 120105, 6966,
  120106, 6967, 120107, 6968, 120108, 6969, 120109, 6970,
  120110, 6971, 120111, 6972, 120112, 6973, 120113, 6974,
  120114, 6975, 120115, 6976, 120116, 6977, 120117, 6978,
  120118, 6979, 120119, 6980, 120120, 6981, 120121, 6982,
  120123, 6983, 120124, 6984, 120125, 6985, 120126, 6986,
  120128, 6987, 120129, 6988, 120130, 6989, 120131, 6990,
  120132, 6991, 120134, 6992, 120138, 6993, 120139, 6994,
  120140, 6995, 120141, 6996, 120142, 6997, 120143, 6998,
  120144, 6999, 120146, 7000, 120147, 7001, 120148, 7002,
  120149, 7003, 120150, 7004, 120151, 7005, 120152, 7006,
  120153, 7007, 120154, 7008, 120155, 7009, 120156, 7010,
  120157, 7011, 120158, 7012, 120159, 7013, 120160, 7014,
  120161, 7015, 120162, 7016, 120163, 7017, 120164, 7018,
  120165, 7019, 120166, 7020, 120167, 7021, 120168, 7022,
  120169, 7023, 120170, 7024, 120171, 7025, 120172, 7026,
  120173, 7027, 120174, 7028, 120175, 7029, 120176, 7030,
  120177, 7031, 120178, 7032, 120179, 7033, 120180, 7034,
  120181, 7035, 120182, 7036, 120183, 7037, 120184, 7038,
  120185, 7039, 120186, 7040, 120187, 7041, 120188, 7042,
  120189, 7043, 120190, 7044, 120191, 7045, 120192, 7046,
  120193, 7047, 120194, 7048, 120195, 7049, 120196, 7050,
  120197, 7051, 120198, 7052, 120199, 7053, 120200, 7054,
  120201, 7055, 120202, 7056, 120203, 7057, 120204, 7058,
  120205, 7059, 120206, 7060, 120207, 7061, 120208, 7062,
  120209, 7063, 120210, 7064, 120211, 7065, 120212, 7066,
  120213, 7067, 120214, 7068, 120215, 7069, 120216, 7070,
  120217, 7071, 120218, 7072, 120219, 7073, 120220, 7074,
  120221, 7075, 120222, 7076, 120223, 7077, 120224, 7078,
  120225, 7079, 120226, 7080, 120227, 7081, 120228, 7082,
  120229, 7083, 120230, 7084, 120231, 7085, 120232, 7086,
  120233, 7087, 120234, 7088, 120235, 7089, 120236, 7090,
  120237, 7091, 120238, 7092, 120239, 7093, 120240, 7094,
  120241, 7095, 120242, 7096, 120243, 7097, 120244, 7098,
  120245, 7099, 120246, 7100, 120247, 7101, 120248, 7102,
  120249, 7103, 120250, 7104, 120251, 7105, 120252, 7106,
  120253, 7107, 120254, 7108, 120255, 7109, 120256, 7110,
  120257, 7111, 120258, 7112, 120259, 7113, 120260, 7114,
  120261, 7115, 120262, 7116, 120263, 7117, 120264, 7118,
  120265, 7119, 120266, 7120, 120267, 7121, 120268, 7122,
  120269, 7123, 120270, 7124, 120271, 7125, 120272, 7126,
  120273, 7127, 120274, 7128, 120275, 7129, 120276, 7130,
  120277, 7131, 120278, 7132, 120279, 7133, 120280, 7134,
  120281, 7135, 120282, 7136, 120283, 7137, 120284, 7138,
  120285, 7139, 120286, 7140, 120287, 7141, 120288, 7142,
  120289, 7143, 120290, 7144, 120291, 7145, 120292, 7146,
  120293, 7147, 120294, 7148, 120295, 7149, 120296, 7150,
  120297, 7151, 120298, 7152, 120299, 7153, 120300, 7154,
  120301, 7155, 120302, 7156, 120303, 7157, 120304, 7158,
  120305, 7159, 120306, 7160, 120307, 7161, 120308, 7162,
  120309, 7163, 120310, 7164, 120311, 7165, 120312, 7166,
  120313, 7167, 120314, 7168, 120315, 7169, 120316, 7170,
  120317, 7171, 120318, 7172, 120319, 7173, 120320, 7174,
  120321, 7175, 120322, 7176, 120323, 7177, 120324, 7178,
  120325, 7179, 120326, 7180, 120327, 7181, 120328, 7182,
  120329, 7183, 120330, 7184, 120331, 7185, 120332, 7186,
  120333, 7187, 120334, 7188, 120335, 7189, 120336, 7190,
  120337, 7191, 120338, 7192, 120339, 7193, 120340, 7194,
  120341, 7195, 120342, 7196, 120343, 7197, 120344, 7198,
  120345, 7199, 120346, 7200, 120347, 7201, 120348, 7202,
  120349, 7203, 120350, 7204, 120351, 7205, 120352, 7206,
  120353, 7207, 120354, 7208, 120355, 7209, 120356, 7210,
  120357, 7211, 120358, 7212, 120359, 7213, 120360, 7214,
  120361, 7215, 120362, 7216, 120363, 7217, 120364, 7218,
  120365, 7219, 120366, 7220, 120367, 7221, 120368, 7222,
  120369, 7223, 120370, 7224, 120371, 7225, 120372, 7226,
  120373, 7227, 120374, 7228, 120375, 7229, 120376, 7230,
  120377, 7231, 120378, 7232, 120379, 7233, 120380, 7234,
  120381, 7235, 120382, 7236, 120383, 7237, 120384, 7238,
  120385, 7239, 120386, 7240, 120387, 7241, 120388, 7242,
  120389, 7243, 120390, 7244, 120391, 7245, 120392, 7246,
  120393, 7247, 120394, 7248, 120395, 7249, 120396, 7250,
  120397, 7251, 120398, 7252, 120399, 7253, 120400, 7254,
  120401, 7255, 120402, 7256, 120403, 7257, 120404, 7258,
  120405, 7259, 120406, 7260, 120407, 7261, 120408, 7262,
  120409, 7263, 120410, 7264, 120411, 7265, 120412, 7266,
  120413, 7267, 120414, 7268, 120415, 7269, 120416, 7270,
  120417, 7271, 120418, 7272, 120419, 7273, 120420, 7274,
  120421, 7275, 120422, 7276, 120423, 7277, 120424, 7278,
  120425, 7279, 120426, 7280, 120427, 7281, 120428, 7282,
  120429, 7283, 120430, 7284, 120431, 7285, 120432, 7286,
  120433, 7287, 120434, 7288, 120435, 7289, 120436, 7290,
  120437, 7291, 120438, 7292, 120439, 7293, 120440, 7294,
  120441, 7295, 120442, 7296, 120443, 7297, 120444, 7298,
  120445, 7299, 120446, 7300, 120447, 7301, 120448, 7302,
  120449, 7303, 120450, 7304, 120451, 7305, 120452, 7306,
  120453, 7307, 120454, 7308, 120455, 7309, 120456, 7310,
  120457, 7311, 120458, 7312, 120459, 7313, 120460, 7314,
  120461, 7315, 120462, 7316, 120463, 7317, 120464, 7318,
  120465, 7319, 120466, 7320, 120467, 7321, 120468, 7322,
  120469, 7323, 120470, 7324, 120471, 7325, 120472, 7326,
  120473, 7327, 120474, 7328, 120475, 7329, 120476, 7330,
  120477, 7331, 120478, 7332, 120479, 7333, 120480, 7334,
  120481, 7335, 120482, 7336, 120483, 7337, 120488, 7338,
  120489, 7339, 120490, 7340, 120491, 7341, 120492, 7342,
  120493, 7343, 120494, 7344, 120495, 7345, 120496, 7346,
  120497, 7347, 120498, 7348, 120499, 7349, 120500, 7350,
  120501, 7351, 120502, 7352, 120503, 7353, 120504, 7354,
  120505, 7355, 120506, 7356, 120507, 7357, 120508, 7358,
  120509, 7359, 120510, 7360, 120511, 7361, 120512, 7362,
  120513, 7363, 120514, 7364, 120515, 7365, 120516, 7366,
  120517, 7367, 120518, 7368, 120519, 7369, 120520, 7370,
  120521, 7371, 120522, 7372, 120523, 7373, 120524, 7374,
  120525, 7375, 120526, 7376, 120527, 7377, 120528, 7378,
  120529, 7379, 120530, 7380, 120531, 7381, 120532, 7382,
  120533, 7383, 120534, 7384, 120535, 7385, 120536, 7386,
  120537, 7387, 120538, 7388, 120539, 7389, 120540, 7390,
  120541, 7391, 120542, 7392, 120543, 7393, 120544, 7394,
  120545, 7395, 120546, 7396, 120547, 7397, 120548, 7398,
  120549, 7399, 120550, 7400, 120551, 7401, 120552, 7402,
  120553, 7403, 120554, 7404, 120555, 7405, 120556, 7406,
  120557, 7407, 120558, 7408, 120559, 7409, 120560, 7410,
  120561, 7411, 120562, 7412, 120563, 7413, 120564, 7414,
  120565, 7415, 120566, 7416, 120567, 7417, 120568, 7418,
  120569, 7419, 120570, 7420, 120571, 7421, 120572, 7422,
  120573, 7423, 120574, 7424, 120575, 7425, 120576, 7426,
  120577, 7427, 120578, 7428, 120579, 7429, 120580, 7430,
  120581, 7431, 120582, 7432, 120583, 7433, 120584, 7434,
  120585, 7435, 120586, 7436, 120587, 7437, 120588, 7438,
  120589, 7439, 120590, 7440, 120591, 7441, 120592, 7442,
  120593, 7443, 120594, 7444, 120595, 7445, 120596, 7446,
  120597, 7447, 120598, 7448, 120599, 7449, 120600, 7450,
  120601, 7451, 120602, 7452, 120603, 7453, 120604, 7454,
  120605, 7455, 120606, 7456, 120607, 7457, 120608, 7458,
  120609, 7459, 120610, 7460, 120611, 7461, 120612, 7462,
  120613, 7463, 120614, 7464, 120615, 7465, 120616, 7466,
  120617, 7467, 120618, 7468, 120619, 7469, 120620, 7470,
  120621, 7471, 120622, 7472, 120623, 7473, 120624, 7474,
  120625, 7475, 120626, 7476, 120627, 7477, 120628, 7478,
  120629, 7479, 120630, 7480, 120631, 7481, 120632, 7482,
  120633, 7483, 120634, 7484, 120635, 7485, 120636, 7486,
  120637, 7487, 120638, 7488, 120639, 7489, 120640, 7490,
  120641, 7491, 120642, 7492, 120643, 7493, 120644, 7494,
  120645, 7495, 120646, 7496, 120647, 7497, 120648, 7498,
  120649, 7499, 120650, 7500, 120651, 7501, 120652, 7502,
  120653, 7503, 120654, 7504, 120655, 7505, 120656, 7506,
  120657, 7507, 120658, 7508, 120659, 7509, 120660, 7510,
  120661, 7511, 120662, 7512, 120663, 7513, 120664, 7514,
  120665, 7515, 120666, 7516, 120667, 7517, 120668, 7518,
  120669, 7519, 120670, 7520, 120671, 7521, 120672, 7522,
  120673, 7523, 120674, 7524, 120675, 7525, 120676, 7526,
  120677, 7527, 120678, 7528, 120679, 7529, 120680, 7530,
  120681, 7531, 120682, 7532, 120683, 7533, 120684, 7534,
  120685, 7535, 120686, 7536, 120687, 7537, 120688, 7538,
  120689, 7539, 120690, 7540, 120691, 7541, 120692, 7542,
  120693, 7543, 120694, 7544, 120695, 7545, 120696, 7546,
  120697, 7547, 120698, 7548, 120699, 7549, 120700, 7550,
  120701, 7551, 120702, 7552, 120703, 7553, 120704, 7554,
  120705, 7555, 120706, 7556, 120707, 7557, 120708, 7558,
  120709, 7559, 120710, 7560, 120711, 7561, 120712, 7562,
  120713, 7563, 120714, 7564, 120715, 7565, 120716, 7566,
  120717, 7567, 120718, 7568, 120719, 7569, 120720, 7570,
  120721, 7571, 120722, 7572, 120723, 7573, 120724, 7574,
  120725, 7575, 120726, 7576, 120727, 7577, 120728, 7578,
  120729, 7579, 120730, 7580, 120731, 7581, 120732, 7582,
  120733, 7583, 120734, 7584, 120735, 7585, 120736, 7586,
  120737, 7587, 120738, 7588, 120739, 7589, 120740, 7590,
  120741, 7591, 120742, 7592, 120743, 7593, 120744, 7594,
  120745, 7595, 120746, 7596, 120747, 7597, 120748, 7598,
  120749, 7599, 120750, 7600, 120751, 7601, 120752, 7602,
  120753, 7603, 120754, 7604, 120755, 7605, 120756, 7606,
  120757, 7607, 120758, 7608, 120759, 7609, 120760, 7610,
  120761, 7611, 120762, 7612, 120763, 7613, 120764, 7614,
  120765, 7615, 120766, 7616, 120767, 7617, 120768, 7618,
  120769, 7619, 120770, 7620, 120771, 7621, 120772, 7622,
  120773, 7623, 120774, 7624, 120775, 7625, 120776, 7626,
  120777, 7627, 120782, 7628, 120783, 7629, 120784, 7630,
  120785, 7631, 120786, 7632, 120787, 7633, 120788, 7634,
  120789, 7635, 120790, 7636, 120791, 7637, 120792, 7638,
  120793, 7639, 120794, 7640, 120795, 7641, 120796, 7642,
  120797, 7643, 120798, 7644, 120799, 7645, 120800, 7646,
  120801, 7647, 120802, 7648, 120803, 7649, 120804, 7650,
  120805, 7651, 120806, 7652, 120807, 7653, 120808, 7654,
  120809, 7655, 120810, 7656, 120811, 7657, 120812, 7658,
  120813, 7659, 120814, 7660, 120815, 7661, 120816, 7662,
  120817, 7663, 120818, 7664, 120819, 7665, 120820, 7666,
  120821, 7667, 120822, 7668, 120823, 7669, 120824, 7670,
  120825, 7671, 120826, 7672, 120827, 7673, 120828, 7674,
  120829, 7675, 120830, 7676, 120831, 7677, 194560, 7678,
  194561, 7679, 194562, 7680, 194563, 7681, 194564, 7682,
  194565, 7683, 194566, 7684, 194567, 7685, 194568, 7686,
  194569, 7687, 194570, 7688, 194571, 7689, 194572, 7690,
  194573, 7691, 194574, 7692, 194575, 7693, 194576, 7694,
  194577, 7695, 194578, 7696, 194579, 7697, 194580, 7698,
  194581, 7699, 194582, 7700, 194583, 7701, 194584, 7702,
  194585, 7703, 194586, 7704, 194587, 7705, 194588, 7706,
  194589, 7707, 194590, 7708, 194591, 7709, 194592, 7710,
  194593, 7711, 194594, 7712, 194595, 7713, 194596, 7714,
  194597, 7715, 194598, 7716, 194599, 7717, 194600, 7718,
  194601, 7719, 194602, 7720, 194603, 7721, 194604, 7722,
  194605, 7723, 194606, 7724, 194607, 7725, 194608, 7726,
  194609, 7727, 194610, 7728, 194611, 7729, 194612, 7730,
  194613, 7731, 194614, 7732, 194615, 7733, 194616, 7734,
  194617, 7735, 194618, 7736, 194619, 7737, 194620, 7738,
  194621, 7739, 194622, 7740, 194623, 7741, 194624, 7742,
  194625, 7743, 194626, 7744, 194627, 7745, 194628, 7746,
  194629, 7747, 194630, 7748, 194631, 7749, 194632, 7750,
  194633, 7751, 194634, 7752, 194635, 7753, 194636, 7754,
  194637, 7755, 194638, 7756, 194639, 7757, 194640, 7758,
  194641, 7759, 194642, 7760, 194643, 7761, 194644, 7762,
  194645, 7763, 194646, 7764, 194647, 7765, 194648, 7766,
  194649, 7767, 194650, 7768, 194651, 7769, 194652, 7770,
  194653, 7771, 194654, 7772, 194655, 7773, 194656, 7774,
  194657, 7775, 194658, 7776, 194659, 7777, 194660, 7778,
  194661, 7779, 194662, 7780, 194663, 7781, 194664, 7782,
  194665, 7783, 194666, 7784, 194667, 7785, 194668, 7786,
  194669, 7787, 194670, 7788, 194671, 7789, 194672, 7790,
  194673, 7791, 194674, 7792, 194675, 7793, 194676, 7794,
  194677, 7795, 194678, 7796, 194679, 7797, 194680, 7798,
  194681, 7799, 194682, 7800, 194683, 7801, 194684, 7802,
  194685, 7803, 194686, 7804, 194687, 7805, 194688, 7806,
  194689, 7807, 194690, 7808, 194691, 7809, 194692, 7810,
  194693, 7811, 194694, 7812, 194695, 7813, 194696, 7814,
  194697, 7815, 194698, 7816, 194699, 7817, 194700, 7818,
  194701, 7819, 194702, 7820, 194703, 7821, 194704, 7822,
  194705, 7823, 194706, 7824, 194707, 7825, 194708, 7826,
  194709, 7827, 194710, 7828, 194711, 7829, 194712, 7830,
  194713, 7831, 194714, 7832, 194715, 7833, 194716, 7834,
  194717, 7835, 194718, 7836, 194719, 7837, 194720, 7838,
  194721, 7839, 194722, 7840, 194723, 7841, 194724, 7842,
  194725, 7843, 194726, 7844, 194727, 7845, 194728, 7846,
  194729, 7847, 194730, 7848, 194731, 7849, 194732, 7850,
  194733, 7851, 194734, 7852, 194735, 7853, 194736, 7854,
  194737, 7855, 194738, 7856, 194739, 7857, 194740, 7858,
  194741, 7859, 194742, 7860, 194743, 7861, 194744, 7862,
  194745, 7863, 194746, 7864, 194747, 7865, 194748, 7866,
  194749, 7867, 194750, 7868, 194751, 7869, 194752, 7870,
  194753, 7871, 194754, 7872, 194755, 7873, 194756, 7874,
  194757, 7875, 194758, 7876, 194759, 7877, 194760, 7878,
  194761, 7879, 194762, 7880, 194763, 7881, 194764, 7882,
  194765, 7883, 194766, 7884, 194767, 7885, 194768, 7886,
  194769, 7887, 194770, 7888, 194771, 7889, 194772, 7890,
  194773, 7891, 194774, 7892, 194775, 7893, 194776, 7894,
  194777, 7895, 194778, 7896, 194779, 7897, 194780, 7898,
  194781, 7899, 194782, 7900, 194783, 7901, 194784, 7902,
  194785, 7903, 194786, 7904, 194787, 7905, 194788, 7906,
  194789, 7907, 194790, 7908, 194791, 7909, 194792, 7910,
  194793, 7911, 194794, 7912, 194795, 7913, 194796, 7914,
  194797, 7915, 194798, 7916, 194799, 7917, 194800, 7918,
  194801, 7919, 194802, 7920, 194803, 7921, 194804, 7922,
  194805, 7923, 194806, 7924, 194807, 7925, 194808, 7926,
  194809, 7927, 194810, 7928, 194811, 7929, 194812, 7930,
  194813, 7931, 194814, 7932, 194815, 7933, 194816, 7934,
  194817, 7935, 194818, 7936, 194819, 7937, 194820, 7938,
  194821, 7939, 194822, 7940, 194823, 7941, 194824, 7942,
  194825, 7943, 194826, 7944, 194827, 7945, 194828, 7946,
  194829, 7947, 194830, 7948, 194831, 7949, 194832, 7950,
  194833, 7951, 194834, 7952, 194835, 7953, 194836, 7954,
  194837, 7955, 194838, 7956, 194839, 7957, 194840, 7958,
  194841, 7959, 194842, 7960, 194843, 7961, 194844, 7962,
  194845, 7963, 194846, 7964, 194847, 7965, 194848, 7966,
  194849, 7967, 194850, 7968, 194851, 7969, 194852, 7970,
  194853, 7971, 194854, 7972, 194855, 7973, 194856, 7974,
  194857, 7975, 194858, 7976, 194859, 7977, 194860, 7978,
  194861, 7979, 194862, 7980, 194863, 7981, 194864, 7982,
  194865, 7983, 194866, 7984, 194867, 7985, 194868, 7986,
  194869, 7987, 194870, 7988, 194871, 7989, 194872, 7990,
  194873, 7991, 194874, 7992, 194875, 7993, 194876, 7994,
  194877, 7995, 194878, 7996, 194879, 7997, 194880, 7998,
  194881, 7999, 194882, 8000, 194883, 8001, 194884, 8002,
  194885, 8003, 194886, 8004, 194887, 8005, 194888, 8006,
  194889, 8007, 194890, 8008, 194891, 8009, 194892, 8010,
  194893, 8011, 194894, 8012, 194895, 8013, 194896, 8014,
  194897, 8015, 194898, 8016, 194899, 8017, 194900, 8018,
  194901, 8019, 194902, 8020, 194903, 8021, 194904, 8022,
  194905, 8023, 194906, 8024, 194907, 8025, 194908, 8026,
  194909, 8027, 194910, 8028, 194911, 8029, 194912, 8030,
  194913, 8031, 194914, 8032, 194915, 8033, 194916, 8034,
  194917, 8035, 194918, 8036, 194919, 8037, 194920, 8038,
  194921, 8039, 194922, 8040, 194923, 8041, 194924, 8042,
  194925, 8043, 194926, 8044, 194927, 8045, 194928, 8046,
  194929, 8047, 194930, 8048, 194931, 8049, 194932, 8050,
  194933, 8051, 194934, 8052, 194935, 8053, 194936, 8054,
  194937, 8055, 194938, 8056, 194939, 8057, 194940, 8058,
  194941, 8059, 194942, 8060, 194943, 8061, 194944, 8062,
  194945, 8063, 194946, 8064, 194947, 8065, 194948, 8066,
  194949, 8067, 194950, 8068, 194951, 8069, 194952, 8070,
  194953, 8071, 194954, 8072, 194955, 8073, 194956, 8074,
  194957, 8075, 194958, 8076, 194959, 8077, 194960, 8078,
  194961, 8079, 194962, 8080, 194963, 8081, 194964, 8082,
  194965, 8083, 194966, 8084, 194967, 8085, 194968, 8086,
  194969, 8087, 194970, 8088, 194971, 8089, 194972, 8090,
  194973, 8091, 194974, 8092, 194975, 8093, 194976, 8094,
  194977, 8095, 194978, 8096, 194979, 8097, 194980, 8098,
  194981, 8099, 194982, 8100, 194983, 8101, 194984, 8102,
  194985, 8103, 194986, 8104, 194987, 8105, 194988, 8106,
  194989, 8107, 194990, 8108, 194991, 8109, 194992, 8110,
  194993, 8111, 194994, 8112, 194995, 8113, 194996, 8114,
  194997, 8115, 194998, 8116, 194999, 8117, 195000, 8118,
  195001, 8119, 195002, 8120, 195003, 8121, 195004, 8122,
  195005, 8123, 195006, 8124, 195007, 8125, 195008, 8126,
  195009, 8127, 195010, 8128, 195011, 8129, 195012, 8130,
  195013, 8131, 195014, 8132, 195015, 8133, 195016, 8134,
  195017, 8135, 195018, 8136, 195019, 8137, 195020, 8138,
  195021, 8139, 195022, 8140, 195023, 8141, 195024, 8142,
  195025, 8143, 195026, 8144, 195027, 8145, 195028, 8146,
  195029, 8147, 195030, 8148, 195031, 8149, 195032, 8150,
  195033, 8151, 195034, 8152, 195035, 8153, 195036, 8154,
  195037, 8155, 195038, 8156, 195039, 8157, 195040, 8158,
  195041, 8159, 195042, 8160, 195043, 8161, 195044, 8162,
  195045, 8163, 195046, 8164, 195047, 8165, 195048, 8166,
  195049, 8167, 195050, 8168, 195051, 8169, 195052, 8170,
  195053, 8171, 195054, 8172, 195055, 8173, 195056, 8174,
  195057, 8175, 195058, 8176, 195059, 8177, 195060, 8178,
  195061, 8179, 195062, 8180, 195063, 8181, 195064, 8182,
  195065, 8183, 195066, 8184, 195067, 8185, 195068, 8186,
  195069, 8187, 195070, 8188, 195071, 8189, 195072, 8190,
  195073, 8191, 195074, 8192, 195075, 8193, 195076, 8194,
  195077, 8195, 195078, 8196, 195079, 8197, 195080, 8198,
  195081, 8199, 195082, 8200, 195083, 8201, 195084, 8202,
  195085, 8203, 195086, 8204, 195087, 8205, 195088, 8206,
  195089, 8207, 195090, 8208, 195091, 8209, 195092, 8210,
  195093, 8211, 195094, 8212, 195095, 8213, 195096, 8214,
  195097, 8215, 195098, 8216, 195099, 8217, 195100, 8218,
  195101, 8219, 8220
};

c_global static const krb5_ui_4 _uckdcmp_decomp[8220] = {
  32, 32, 776, 97, 32, 772, 50, 51,
  32, 769, 956, 32, 807, 49, 111, 49,
  8260, 52, 49, 8260, 50, 51, 8260, 52,
  65, 768, 65, 769, 65, 770, 65, 771,
  65, 776, 65, 778, 67, 807, 69, 768,
  69, 769, 69, 770, 69, 776, 73, 768,
  73, 769, 73, 770, 73, 776, 78, 771,
  79, 768, 79, 769, 79, 770, 79, 771,
  79, 776, 85, 768, 85, 769, 85, 770,
  85, 776, 89, 769, 97, 768, 97, 769,
  97, 770, 97, 771, 97, 776, 97, 778,
  99, 807, 101, 768, 101, 769, 101, 770,
  101, 776, 105, 768, 105, 769, 105, 770,
  105, 776, 110, 771, 111, 768, 111, 769,
  111, 770, 111, 771, 111, 776, 117, 768,
  117, 769, 117, 770, 117, 776, 121, 769,
  121, 776, 65, 772, 97, 772, 65, 774,
  97, 774, 65, 808, 97, 808, 67, 769,
  99, 769, 67, 770, 99, 770, 67, 775,
  99, 775, 67, 780, 99, 780, 68, 780,
  100, 780, 69, 772, 101, 772, 69, 774,
  101, 774, 69, 775, 101, 775, 69, 808,
  101, 808, 69, 780, 101, 780, 71, 770,
  103, 770, 71, 774, 103, 774, 71, 775,
  103, 775, 71, 807, 103, 807, 72, 770,
  104, 770, 73, 771, 105, 771, 73, 772,
  105, 772, 73, 774, 105, 774, 73, 808,
  105, 808, 73, 775, 73, 74, 105, 106,
  74, 770, 106, 770, 75, 807, 107, 807,
  76, 769, 108, 769, 76, 807, 108, 807,
  76, 780, 108, 780, 76, 183, 108, 183,
  78, 769, 110, 769, 78, 807, 110, 807,
  78, 780, 110, 780, 700, 110, 79, 772,
  111, 772, 79, 774, 111, 774, 79, 779,
  111, 779, 82, 769, 114, 769, 82, 807,
  114, 807, 82, 780, 114, 780, 83, 769,
  115, 769, 83, 770, 115, 770, 83, 807,
  115, 807, 83, 780, 115, 780, 84, 807,
  116, 807, 84, 780, 116, 780, 85, 771,
  117, 771, 85, 772, 117, 772, 85, 774,
  117, 774, 85, 778, 117, 778, 85, 779,
  117, 779, 85, 808, 117, 808, 87, 770,
  119, 770, 89, 770, 121, 770, 89, 776,
  90, 769, 122, 769, 90, 775, 122, 775,
  90, 780, 122, 780, 115, 79, 795, 111,
  795, 85, 795, 117, 795, 68, 90, 780,
  68, 122, 780, 100, 122, 780, 76, 74,
  76, 106, 108, 106, 78, 74, 78, 106,
  110, 106, 65, 780, 97, 780, 73, 780,
  105, 780, 79, 780, 111, 780, 85, 780,
  117, 780, 85, 776, 772, 117, 776, 772,
  85, 776, 769, 117, 776, 769, 85, 776,
  780, 117, 776, 780, 85, 776, 768, 117,
  776, 768, 65, 776, 772, 97, 776, 772,
  65, 775, 772, 97, 775, 772, 198, 772,
  230, 772, 71, 780, 103, 780, 75, 780,
  107, 780, 79, 808, 111, 808, 79, 808,
  772, 111, 808, 772, 439, 780, 658, 780,
  106, 780, 68, 90, 68, 122, 100, 122,
  71, 769, 103, 769, 78, 768, 110, 768,
  65, 778, 769, 97, 778, 769, 198, 769,
  230, 769, 216, 769, 248, 769, 65, 783,
  97, 783, 65, 785, 97, 785, 69, 783,
  101, 783, 69, 785, 101, 785, 73, 783,
  105, 783, 73, 785, 105, 785, 79, 783,
  111, 783, 79, 785, 111, 785, 82, 783,
  114, 783, 82, 785, 114, 785, 85, 783,
  117, 783, 85, 785, 117, 785, 83, 806,
  115, 806, 84, 806, 116, 806, 72, 780,
  104, 780, 65, 775, 97, 775, 69, 807,
  101, 807, 79, 776, 772, 111, 776, 772,
  79, 771, 772, 111, 771, 772, 79, 775,
  111, 775, 79, 775, 772, 111, 775, 772,
  89, 772, 121, 772, 104, 614, 106, 114,
  633, 635, 641, 119, 121, 32, 774, 32,
  775, 32, 778, 32, 808, 32, 771, 32,
  779, 611, 108, 115, 120, 661, 768, 769,
  787, 776, 769, 697, 32, 837, 59, 32,
  769, 32, 776, 769, 913, 769, 183, 917,
  769, 919, 769, 921, 769, 927, 769, 933,
  769, 937, 769, 953, 776, 769, 921, 776,
  933, 776, 945, 769, 949, 769, 951, 769,
  953, 769, 965, 776, 769, 953, 776, 965,
  776, 959, 769, 965, 769, 969, 769, 946,
  952, 933, 933, 769, 933, 776, 966, 960,
  954, 961, 962, 920, 949, 1045, 768, 1045,
  776, 1043, 769, 1030, 776, 1050, 769, 1048,
  768, 1059, 774, 1048, 774, 1080, 774, 1077,
  768, 1077, 776, 1075, 769, 1110, 776, 1082,
  769, 1080, 768, 1091, 774, 1140, 783, 1141,
  783, 1046, 774, 1078, 774, 1040, 774, 1072,
  774, 1040, 776, 1072, 776, 1045, 774, 1077,
  774, 1240, 776, 1241, 776, 1046, 776, 1078,
  776, 1047, 776, 1079, 776, 1048, 772, 1080,
  772, 1048, 776, 1080, 776, 1054, 776, 1086,
  776, 1256, 776, 1257, 776, 1069, 776, 1101,
  776, 1059, 772, 1091, 772, 1059, 776, 1091,
  776, 1059, 779, 1091, 779, 1063, 776, 1095,
  776, 1067, 776, 1099, 776, 1381, 1410, 1575,
  1619, 1575, 1620, 1608, 1620, 1575, 1621, 1610,
  1620, 1575, 1652, 1608, 1652, 1735, 1652, 1610,
  1652, 1749, 1620, 1729, 1620, 1746, 1620, 2344,
  2364, 2352, 2364, 2355, 2364, 2325, 2364, 2326,
  2364, 2327, 2364, 2332, 2364, 2337, 2364, 2338,
  2364, 2347, 2364, 2351, 2364, 2503, 2494, 2503,
  2519, 2465, 2492, 2466, 2492, 2479, 2492, 2610,
  2620, 2616, 2620, 2582, 2620, 2583, 2620, 2588,
  2620, 2603, 2620, 2887, 2902, 2887, 2878, 2887,
  2903, 2849, 2876, 2850, 2876, 2962, 3031, 3014,
  3006, 3015, 3006, 3014, 3031, 3142, 3158, 3263,
  3285, 3270, 3285, 3270, 3286, 3270, 3266, 3270,
  3266, 3285, 3398, 3390, 3399, 3390, 3398, 3415,
  3545, 3530, 3545, 3535, 3545, 3535, 3530, 3545,
  3551, 3661, 3634, 3789, 3762, 3755, 3737, 3755,
  3745, 3851, 3906, 4023, 3916, 4023, 3921, 4023,
  3926, 4023, 3931, 4023, 3904, 4021, 3953, 3954,
  3953, 3956, 4018, 3968, 4018, 3953, 3968, 4019,
  3968, 4019, 3953, 3968, 3953, 3968, 3986, 4023,
  3996, 4023, 4001, 4023, 4006, 4023, 4011, 4023,
  3984, 4021, 4133, 4142, 65, 805, 97, 805,
  66, 775, 98, 775, 66, 803, 98, 803,
  66, 817, 98, 817, 67, 807, 769, 99,
  807, 769, 68, 775, 100, 775, 68, 803,
  100, 803, 68, 817, 100, 817, 68, 807,
  100, 807, 68, 813, 100, 813, 69, 772,
  768, 101, 772, 768, 69, 772, 769, 101,
  772, 769, 69, 813, 101, 813, 69, 816,
  101, 816, 69, 807, 774, 101, 807, 774,
  70, 775, 102, 775, 71, 772, 103, 772,
  72, 775, 104, 775, 72, 803, 104, 803,
  72, 776, 104, 776, 72, 807, 104, 807,
  72, 814, 104, 814, 73, 816, 105, 816,
  73, 776, 769, 105, 776, 769, 75, 769,
  107, 769, 75, 803, 107, 803, 75, 817,
  107, 817, 76, 803, 108, 803, 76, 803,
  772, 108, 803, 772, 76, 817, 108, 817,
  76, 813, 108, 813, 77, 769, 109, 769,
  77, 775, 109, 775, 77, 803, 109, 803,
  78, 775, 110, 775, 78, 803, 110, 803,
  78, 817, 110, 817, 78, 813, 110, 813,
  79, 771, 769, 111, 771, 769, 79, 771,
  776, 111, 771, 776, 79, 772, 768, 111,
  772, 768, 79, 772, 769, 111, 772, 769,
  80, 769, 112, 769, 80, 775, 112, 775,
  82, 775, 114, 775, 82, 803, 114, 803,
  82, 803, 772, 114, 803, 772, 82, 817,
  114, 817, 83, 775, 115, 775, 83, 803,
  115, 803, 83, 769, 775, 115, 769, 775,
  83, 780, 775, 115, 780, 775, 83, 803,
  775, 115, 803, 775, 84, 775, 116, 775,
  84, 803, 116, 803, 84, 817, 116, 817,
  84, 813, 116, 813, 85, 804, 117, 804,
  85, 816, 117, 816, 85, 813, 117, 813,
  85, 771, 769, 117, 771, 769, 85, 772,
  776, 117, 772, 776, 86, 771, 118, 771,
  86, 803, 118, 803, 87, 768, 119, 768,
  87, 769, 119, 769, 87, 776, 119, 776,
  87, 775, 119, 775, 87, 803, 119, 803,
  88, 775, 120, 775, 88, 776, 120, 776,
  89, 775, 121, 775, 90, 770, 122, 770,
  90, 803, 122, 803, 90, 817, 122, 817,
  104, 817, 116, 776, 119, 778, 121, 778,
  97, 702, 115, 775, 65, 803, 97, 803,
  65, 777, 97, 777, 65, 770, 769, 97,
  770, 769, 65, 770, 768, 97, 770, 768,
  65, 770, 777, 97, 770, 777, 65, 770,
  771, 97, 770, 771, 65, 803, 770, 97,
  803, 770, 65, 774, 769, 97, 774, 769,
  65, 774, 768, 97, 774, 768, 65, 774,
  777, 97, 774, 777, 65, 774, 771, 97,
  774, 771, 65, 803, 774, 97, 803, 774,
  69, 803, 101, 803, 69, 777, 101, 777,
  69, 771, 101, 771, 69, 770, 769, 101,
  770, 769, 69, 770, 768, 101, 770, 768,
  69, 770, 777, 101, 770, 777, 69, 770,
  771, 101, 770, 771, 69, 803, 770, 101,
  803, 770, 73, 777, 105, 777, 73, 803,
  105, 803, 79, 803, 111, 803, 79, 777,
  111, 777, 79, 770, 769, 111, 770, 769,
  79, 770, 768, 111, 770, 768, 79, 770,
  777, 111, 770, 777, 79, 770, 771, 111,
  770, 771, 79, 803, 770, 111, 803, 770,
  79, 795, 769, 111, 795, 769, 79, 795,
  768, 111, 795, 768, 79, 795, 777, 111,
  795, 777, 79, 795, 771, 111, 795, 771,
  79, 795, 803, 111, 795, 803, 85, 803,
  117, 803, 85, 777, 117, 777, 85, 795,
  769, 117, 795, 769, 85, 795, 768, 117,
  795, 768, 85, 795, 777, 117, 795, 777,
  85, 795, 771, 117, 795, 771, 85, 795,
  803, 117, 795, 803, 89, 768, 121, 768,
  89, 803, 121, 803, 89, 777, 121, 777,
  89, 771, 121, 771, 945, 787, 945, 788,
  945, 787, 768, 945, 788, 768, 945, 787,
  769, 945, 788, 769, 945, 787, 834, 945,
  788, 834, 913, 787, 913, 788, 913, 787,
  768, 913, 788, 768, 913, 787, 769, 913,
  788, 769, 913, 787, 834, 913, 788, 834,
  949, 787, 949, 788, 949, 787, 768, 949,
  788, 768, 949, 787, 769, 949, 788, 769,
  917, 787, 917, 788, 917, 787, 768, 917,
  788, 768, 917, 787, 769, 917, 788, 769,
  951, 787, 951, 788, 951, 787, 768, 951,
  788, 768, 951, 787, 769, 951, 788, 769,
  951, 787, 834, 951, 788, 834, 919, 787,
  919, 788, 919, 787, 768, 919, 788, 768,
  919, 787, 769, 919, 788, 769, 919, 787,
  834, 919, 788, 834, 953, 787, 953, 788,
  953, 787, 768, 953, 788, 768, 953, 787,
  769, 953, 788, 769, 953, 787, 834, 953,
  788, 834, 921, 787, 921, 788, 921, 787,
  768, 921, 788, 768, 921, 787, 769, 921,
  788, 769, 921, 787, 834, 921, 788, 834,
  959, 787, 959, 788, 959, 787, 768, 959,
  788, 768, 959, 787, 769, 959, 788, 769,
  927, 787, 927, 788, 927, 787, 768, 927,
  788, 768, 927, 787, 769, 927, 788, 769,
  965, 787, 965, 788, 965, 787, 768, 965,
  788, 768, 965, 787, 769, 965, 788, 769,
  965, 787, 834, 965, 788, 834, 933, 788,
  933, 788, 768, 933, 788, 769, 933, 788,
  834, 969, 787, 969, 788, 969, 787, 768,
  969, 788, 768, 969, 787, 769, 969, 788,
  769, 969, 787, 834, 969, 788, 834, 937,
  787, 937, 788, 937, 787, 768, 937, 788,
  768, 937, 787, 769, 937, 788, 769, 937,
  787, 834, 937, 788, 834, 945, 768, 945,
  769, 949, 768, 949, 769, 951, 768, 951,
  769, 953, 768, 953, 769, 959, 768, 959,
  769, 965, 768, 965, 769, 969, 768, 969,
  769, 945, 787, 837, 945, 788, 837, 945,
  787, 768, 837, 945, 788, 768, 837, 945,
  787, 769, 837, 945, 788, 769, 837, 945,
  787, 834, 837, 945, 788, 834, 837, 913,
  787, 837, 913, 788, 837, 913, 787, 768,
  837, 913, 788, 768, 837, 913, 787, 769,
  837, 913, 788, 769, 837, 913, 787, 834,
  837, 913, 788, 834, 837, 951, 787, 837,
  951, 788, 837, 951, 787, 768, 837, 951,
  788, 768, 837, 951, 787, 769, 837, 951,
  788, 769, 837, 951, 787, 834, 837, 951,
  788, 834, 837, 919, 787, 837, 919, 788,
  837, 919, 787, 768, 837, 919, 788, 768,
  837, 919, 787, 769, 837, 919, 788, 769,
  837, 919, 787, 834, 837, 919, 788, 834,
  837, 969, 787, 837, 969, 788, 837, 969,
  787, 768, 837, 969, 788, 768, 837, 969,
  787, 769, 837, 969, 788, 769, 837, 969,
  787, 834, 837, 969, 788, 834, 837, 937,
  787, 837, 937, 788, 837, 937, 787, 768,
  837, 937, 788, 768, 837, 937, 787, 769,
  837, 937, 788, 769, 837, 937, 787, 834,
  837, 937, 788, 834, 837, 945, 774, 945,
  772, 945, 768, 837, 945, 837, 945, 769,
  837, 945, 834, 945, 834, 837, 913, 774,
  913, 772, 913, 768, 913, 769, 913, 837,
  32, 787, 953, 32, 787, 32, 834, 32,
  776, 834, 951, 768, 837, 951, 837, 951,
  769, 837, 951, 834, 951, 834, 837, 917,
  768, 917, 769, 919, 768, 919, 769, 919,
  837, 32, 787, 768, 32, 787, 769, 32,
  787, 834, 953, 774, 953, 772, 953, 776,
  768, 953, 776, 769, 953, 834, 953, 776,
  834, 921, 774, 921, 772, 921, 768, 921,
  769, 32, 788, 768, 32, 788, 769, 32,
  788, 834, 965, 774, 965, 772, 965, 776,
  768, 965, 776, 769, 961, 787, 961, 788,
  965, 834, 965, 776, 834, 933, 774, 933,
  772, 933, 768, 933, 769, 929, 788, 32,
  776, 768, 32, 776, 769, 96, 969, 768,
  837, 969, 837, 969, 769, 837, 969, 834,
  969, 834, 837, 927, 768, 927, 769, 937,
  768, 937, 769, 937, 837, 32, 769, 32,
  788, 32, 32, 32, 32, 32, 32, 32,
  32, 32, 32, 32, 8208, 32, 819, 46,
  46, 46, 46, 46, 46, 32, 8242, 8242,
  8242, 8242, 8242, 8245, 8245, 8245, 8245, 8245,
  33, 33, 32, 773, 63, 63, 63, 33,
  33, 63, 8242, 8242, 8242, 8242, 32, 48,
  105, 52, 53, 54, 55, 56, 57, 43,
  8722, 61, 40, 41, 110, 48, 49, 50,
  51, 52, 53, 54, 55, 56, 57, 43,
  8722, 61, 40, 41, 82, 115, 97, 47,
  99, 97, 47, 115, 67, 176, 67, 99,
  47, 111, 99, 47, 117, 400, 176, 70,
  103, 72, 72, 72, 104, 295, 73, 73,
  76, 108, 78, 78, 111, 80, 81, 82,
  82, 82, 83, 77, 84, 69, 76, 84,
  77, 90, 937, 90, 75, 65, 778, 66,
  67, 101, 69, 70, 77, 111, 1488, 1489,
  1490, 1491, 105, 947, 915, 928, 8721, 68,
  100, 101, 105, 106, 49, 8260, 51, 50,
  8260, 51, 49, 8260, 53, 50, 8260, 53,
  51, 8260, 53, 52, 8260, 53, 49, 8260,
  54, 53, 8260, 54, 49, 8260, 56, 51,
  8260, 56, 53, 8260, 56, 55, 8260, 56,
  49, 8260, 73, 73, 73, 73, 73, 73,
  73, 86, 86, 86, 73, 86, 73, 73,
  86, 73, 73, 73, 73, 88, 88, 88,
  73, 88, 73, 73, 76, 67, 68, 77,
  105, 105, 105, 105, 105, 105, 105, 118,
  118, 118, 105, 118, 105, 105, 118, 105,
  105, 105, 105, 120, 120, 120, 105, 120,
  105, 105, 108, 99, 100, 109, 8592, 824,
  8594, 824, 8596, 824, 8656, 824, 8660, 824,
  8658, 824, 8707, 824, 8712, 824, 8715, 824,
  8739, 824, 8741, 824, 8747, 8747, 8747, 8747,
  8747, 8750, 8750, 8750, 8750, 8750, 8764, 824,
  8771, 824, 8773, 824, 8776, 824, 61, 824,
  8801, 824, 8781, 824, 60, 824, 62, 824,
  8804, 824, 8805, 824, 8818, 824, 8819, 824,
  8822, 824, 8823, 824, 8826, 824, 8827, 824,
  8834, 824, 8835, 824, 8838, 824, 8839, 824,
  8866, 824, 8872, 824, 8873, 824, 8875, 824,
  8828, 824, 8829, 824, 8849, 824, 8850, 824,
  8882, 824, 8883, 824, 8884, 824, 8885, 824,
  12296, 12297, 49, 50, 51, 52, 53, 54,
  55, 56, 57, 49, 48, 49, 49, 49,
  50, 49, 51, 49, 52, 49, 53, 49,
  54, 49, 55, 49, 56, 49, 57, 50,
  48, 40, 49, 41, 40, 50, 41, 40,
  51, 41, 40, 52, 41, 40, 53, 41,
  40, 54, 41, 40, 55, 41, 40, 56,
  41, 40, 57, 41, 40, 49, 48, 41,
  40, 49, 49, 41, 40, 49, 50, 41,
  40, 49, 51, 41, 40, 49, 52, 41,
  40, 49, 53, 41, 40, 49, 54, 41,
  40, 49, 55, 41, 40, 49, 56, 41,
  40, 49, 57, 41, 40, 50, 48, 41,
  49, 46, 50, 46, 51, 46, 52, 46,
  53, 46, 54, 46, 55, 46, 56, 46,
  57, 46, 49, 48, 46, 49, 49, 46,
  49, 50, 46, 49, 51, 46, 49, 52,
  46, 49, 53, 46, 49, 54, 46, 49,
  55, 46, 49, 56, 46, 49, 57, 46,
  50, 48, 46, 40, 97, 41, 40, 98,
  41, 40, 99, 41, 40, 100, 41, 40,
  101, 41, 40, 102, 41, 40, 103, 41,
  40, 104, 41, 40, 105, 41, 40, 106,
  41, 40, 107, 41, 40, 108, 41, 40,
  109, 41, 40, 110, 41, 40, 111, 41,
  40, 112, 41, 40, 113, 41, 40, 114,
  41, 40, 115, 41, 40, 116, 41, 40,
  117, 41, 40, 118, 41, 40, 119, 41,
  40, 120, 41, 40, 121, 41, 40, 122,
  41, 65, 66, 67, 68, 69, 70, 71,
  72, 73, 74, 75, 76, 77, 78, 79,
  80, 81, 82, 83, 84, 85, 86, 87,
  88, 89, 90, 97, 98, 99, 100, 101,
  102, 103, 104, 105, 106, 107, 108, 109,
  110, 111, 112, 113, 114, 115, 116, 117,
  118, 119, 120, 121, 122, 48, 8747, 8747,
  8747, 8747, 58, 58, 61, 61, 61, 61,
  61, 61, 10973, 824, 27597, 40863, 19968, 20008,
  20022, 20031, 20057, 20101, 20108, 20128, 20154, 20799,
  20837, 20843, 20866, 20886, 20907, 20960, 20981, 20992,
  21147, 21241, 21269, 21274, 21304, 21313, 21340, 21353,
  21378, 21430, 21448, 21475, 22231, 22303, 22763, 22786,
  22794, 22805, 22823, 22899, 23376, 23424, 23544, 23567,
  23586, 23608, 23662, 23665, 24027, 24037, 24049, 24062,
  24178, 24186, 24191, 24308, 24318, 24331, 24339, 24400,
  24417, 24435, 24515, 25096, 25142, 25163, 25903, 25908,
  25991, 26007, 26020, 26041, 26080, 26085, 26352, 26376,
  26408, 27424, 27490, 27513, 27571, 27595, 27604, 27611,
  27663, 27668, 27700, 28779, 29226, 29238, 29243, 29247,
  29255, 29273, 29275, 29356, 29572, 29577, 29916, 29926,
  29976, 29983, 29992, 30000, 30091, 30098, 30326, 30333,
  30382, 30399, 30446, 30683, 30690, 30707, 31034, 31160,
  31166, 31348, 31435, 31481, 31859, 31992, 32566, 32593,
  32650, 32701, 32769, 32780, 32786, 32819, 32895, 32905,
  33251, 33258, 33267, 33276, 33292, 33307, 33311, 33390,
  33394, 33400, 34381, 34411, 34880, 34892, 34915, 35198,
  35211, 35282, 35328, 35895, 35910, 35925, 35960, 35997,
  36196, 36208, 36275, 36523, 36554, 36763, 36784, 36789,
  37009, 37193, 37318, 37324, 37329, 38263, 38272, 38428,
  38582, 38585, 38632, 38737, 38750, 38754, 38761, 38859,
  38893, 38899, 38913, 39080, 39131, 39135, 39318, 39321,
  39340, 39592, 39640, 39647, 39717, 39727, 39730, 39740,
  39770, 40165, 40565, 40575, 40613, 40635, 40643, 40653,
  40657, 40697, 40701, 40718, 40723, 40736, 40763, 40778,
  40786, 40845, 40860, 40864, 32, 12306, 21313, 21316,
  21317, 12363, 12441, 12365, 12441, 12367, 12441, 12369,
  12441, 12371, 12441, 12373, 12441, 12375, 12441, 12377,
  12441, 12379, 12441, 12381, 12441, 12383, 12441, 12385,
  12441, 12388, 12441, 12390, 12441, 12392, 12441, 12399,
  12441, 12399, 12442, 12402, 12441, 12402, 12442, 12405,
  12441, 12405, 12442, 12408, 12441, 12408, 12442, 12411,
  12441, 12411, 12442, 12358, 12441, 32, 12441, 32,
  12442, 12445, 12441, 12424, 12426, 12459, 12441, 12461,
  12441, 12463, 12441, 12465, 12441, 12467, 12441, 12469,
  12441, 12471, 12441, 12473, 12441, 12475, 12441, 12477,
  12441, 12479, 12441, 12481, 12441, 12484, 12441, 12486,
  12441, 12488, 12441, 12495, 12441, 12495, 12442, 12498,
  12441, 12498, 12442, 12501, 12441, 12501, 12442, 12504,
  12441, 12504, 12442, 12507, 12441, 12507, 12442, 12454,
  12441, 12527, 12441, 12528, 12441, 12529, 12441, 12530,
  12441, 12541, 12441, 12467, 12488, 4352, 4353, 4522,
  4354, 4524, 4525, 4355, 4356, 4357, 4528, 4529,
  4530, 4531, 4532, 4533, 4378, 4358, 4359, 4360,
  4385, 4361, 4362, 4363, 4364, 4365, 4366, 4367,
  4368, 4369, 4370, 4449, 4450, 4451, 4452, 4453,
  4454, 4455, 4456, 4457, 4458, 4459, 4460, 4461,
  4462, 4463, 4464, 4465, 4466, 4467, 4468, 4469,
  4448, 4372, 4373, 4551, 4552, 4556, 4558, 4563,
  4567, 4569, 4380, 4573, 4575, 4381, 4382, 4384,
  4386, 4387, 4391, 4393, 4395, 4396, 4397, 4398,
  4399, 4402, 4406, 4416, 4423, 4428, 4593, 4594,
  4439, 4440, 4441, 4484, 4485, 4488, 4497, 4498,
  4500, 4510, 4513, 19968, 20108, 19977, 22235, 19978,
  20013, 19979, 30002, 20057, 19993, 19969, 22825, 22320,
  20154, 40, 4352, 41, 40, 4354, 41, 40,
  4355, 41, 40, 4357, 41, 40, 4358, 41,
  40, 4359, 41, 40, 4361, 41, 40, 4363,
  41, 40, 4364, 41, 40, 4366, 41, 40,
  4367, 41, 40, 4368, 41, 40, 4369, 41,
  40, 4370, 41, 40, 4352, 4449, 41, 40,
  4354, 4449, 41, 40, 4355, 4449, 41, 40,
  4357, 4449, 41, 40, 4358, 4449, 41, 40,
  4359, 4449, 41, 40, 4361, 4449, 41, 40,
  4363, 4449, 41, 40, 4364, 4449, 41, 40,
  4366, 4449, 41, 40, 4367, 4449, 41, 40,
  4368, 4449, 41, 40, 4369, 4449, 41, 40,
  4370, 4449, 41, 40, 4364, 4462, 41, 40,
  19968, 41, 40, 20108, 41, 40, 19977, 41,
  40, 22235, 41, 40, 20116, 41, 40, 20845,
  41, 40, 19971, 41, 40, 20843, 41, 40,
  20061, 41, 40, 21313, 41, 40, 26376, 41,
  40, 28779, 41, 40, 27700, 41, 40, 26408,
  41, 40, 37329, 41, 40, 22303, 41, 40,
  26085, 41, 40, 26666, 41, 40, 26377, 41,
  40, 31038, 41, 40, 21517, 41, 40, 29305,
  41, 40, 36001, 41, 40, 31069, 41, 40,
  21172, 41, 40, 20195, 41, 40, 21628, 41,
  40, 23398, 41, 40, 30435, 41, 40, 20225,
  41, 40, 36039, 41, 40, 21332, 41, 40,
  31085, 41, 40, 20241, 41, 40, 33258, 41,
  40, 33267, 41, 50, 49, 50, 50, 50,
  51, 50, 52, 50, 53, 50, 54, 50,
  55, 50, 56, 50, 57, 51, 48, 51,
  49, 51, 50, 51, 51, 51, 52, 51,
  53, 4352, 4354, 4355, 4357, 4358, 4359, 4361,
  4363, 4364, 4366, 4367, 4368, 4369, 4370, 4352,
  4449, 4354, 4449, 4355, 4449, 4357, 4449, 4358,
  4449, 4359, 4449, 4361, 4449, 4363, 4449, 4364,
  4449, 4366, 4449, 4367, 4449, 4368, 4449, 4369,
  4449, 4370, 4449, 19968, 20108, 19977, 22235, 20116,
  20845, 19971, 20843, 20061, 21313, 26376, 28779, 27700,
  26408, 37329, 22303, 26085, 26666, 26377, 31038, 21517,
  29305, 36001, 31069, 21172, 31192, 30007, 22899, 36969,
  20778, 21360, 27880, 38917, 20241, 20889, 27491, 19978,
  20013, 19979, 24038, 21491, 21307, 23447, 23398, 30435,
  20225, 36039, 21332, 22812, 51, 54, 51, 55,
  51, 56, 51, 57, 52, 48, 52, 49,
  52, 50, 52, 51, 52, 52, 52, 53,
  52, 54, 52, 55, 52, 56, 52, 57,
  53, 48, 49, 26376, 50, 26376, 51, 26376,
  52, 26376, 53, 26376, 54, 26376, 55, 26376,
  56, 26376, 57, 26376, 49, 48, 26376, 49,
  49, 26376, 49, 50, 26376, 12450, 12452, 12454,
  12456, 12458, 12459, 12461, 12463, 12465, 12467, 12469,
  12471, 12473, 12475, 12477, 12479, 12481, 12484, 12486,
  12488, 12490, 12491, 12492, 12493, 12494, 12495, 12498,
  12501, 12504, 12507, 12510, 12511, 12512, 12513, 12514,
  12516, 12518, 12520, 12521, 12522, 12523, 12524, 12525,
  12527, 12528, 12529, 12530, 12450, 12495, 12442, 12540,
  12488, 12450, 12523, 12501, 12449, 12450, 12531, 12504,
  12442, 12450, 12450, 12540, 12523, 12452, 12491, 12531,
  12463, 12441, 12452, 12531, 12481, 12454, 12457, 12531,
  12456, 12473, 12463, 12540, 12488, 12441, 12456, 12540,
  12459, 12540, 12458, 12531, 12473, 12458, 12540, 12512,
  12459, 12452, 12522, 12459, 12521, 12483, 12488, 12459,
  12525, 12522, 12540, 12459, 12441, 12525, 12531, 12459,
  12441, 12531, 12510, 12461, 12441, 12459, 12441, 12461,
  12441, 12491, 12540, 12461, 12517, 12522, 12540, 12461,
  12441, 12523, 12479, 12441, 12540, 12461, 12525, 12461,
  12525, 12463, 12441, 12521, 12512, 12461, 12525, 12513,
  12540, 12488, 12523, 12461, 12525, 12527, 12483, 12488,
  12463, 12441, 12521, 12512, 12463, 12441, 12521, 12512,
  12488, 12531, 12463, 12523, 12475, 12441, 12452, 12525,
  12463, 12525, 12540, 12493, 12465, 12540, 12473, 12467,
  12523, 12490, 12467, 12540, 12507, 12442, 12469, 12452,
  12463, 12523, 12469, 12531, 12481, 12540, 12512, 12471,
  12522, 12531, 12463, 12441, 12475, 12531, 12481, 12475,
  12531, 12488, 12479, 12441, 12540, 12473, 12486, 12441,
  12471, 12488, 12441, 12523, 12488, 12531, 12490, 12494,
  12494, 12483, 12488, 12495, 12452, 12484, 12495, 12442,
  12540, 12475, 12531, 12488, 12495, 12442, 12540, 12484,
  12495, 12441, 12540, 12524, 12523, 12498, 12442, 12450,
  12473, 12488, 12523, 12498, 12442, 12463, 12523, 12498,
  12442, 12467, 12498, 12441, 12523, 12501, 12449, 12521,
  12483, 12488, 12441, 12501, 12451, 12540, 12488, 12501,
  12441, 12483, 12471, 12455, 12523, 12501, 12521, 12531,
  12504, 12463, 12479, 12540, 12523, 12504, 12442, 12477,
  12504, 12442, 12491, 12498, 12504, 12523, 12484, 12504,
  12442, 12531, 12473, 12504, 12442, 12540, 12471, 12441,
  12504, 12441, 12540, 12479, 12507, 12442, 12452, 12531,
  12488, 12507, 12441, 12523, 12488, 12507, 12531, 12507,
  12442, 12531, 12488, 12441, 12507, 12540, 12523, 12507,
  12540, 12531, 12510, 12452, 12463, 12525, 12510, 12452,
  12523, 12510, 12483, 12495, 12510, 12523, 12463, 12510,
  12531, 12471, 12519, 12531, 12511, 12463, 12525, 12531,
  12511, 12522, 12511, 12522, 12495, 12441, 12540, 12523,
  12513, 12459, 12441, 12513, 12459, 12441, 12488, 12531,
  12513, 12540, 12488, 12523, 12516, 12540, 12488, 12441,
  12516, 12540, 12523, 12518, 12450, 12531, 12522, 12483,
  12488, 12523, 12522, 12521, 12523, 12498, 12442, 12540,
  12523, 12540, 12501, 12441, 12523, 12524, 12512, 12524,
  12531, 12488, 12465, 12441, 12531, 12527, 12483, 12488,
  48, 28857, 49, 28857, 50, 28857, 51, 28857,
  52, 28857, 53, 28857, 54, 28857, 55, 28857,
  56, 28857, 57, 28857, 49, 48, 28857, 49,
  49, 28857, 49, 50, 28857, 49, 51, 28857,
  49, 52, 28857, 49, 53, 28857, 49, 54,
  28857, 49, 55, 28857, 49, 56, 28857, 49,
  57, 28857, 50, 48, 28857, 50, 49, 28857,
  50, 50, 28857, 50, 51, 28857, 50, 52,
  28857, 104, 80, 97, 100, 97, 65, 85,
  98, 97, 114, 111, 86, 112, 99, 24179,
  25104, 26157, 21644, 22823, 27491, 26126, 27835, 26666,
  24335, 20250, 31038, 112, 65, 110, 65, 956,
  65, 109, 65, 107, 65, 75, 66, 77,
  66, 71, 66, 99, 97, 108, 107, 99,
  97, 108, 112, 70, 110, 70, 956, 70,
  956, 103, 109, 103, 107, 103, 72, 122,
  107, 72, 122, 77, 72, 122, 71, 72,
  122, 84, 72, 122, 956, 108, 109, 108,
  100, 108, 107, 108, 102, 109, 110, 109,
  956, 109, 109, 109, 99, 109, 107, 109,
  109, 109, 50, 99, 109, 50, 109, 50,
  107, 109, 50, 109, 109, 51, 99, 109,
  51, 109, 51, 107, 109, 51, 109, 8725,
  115, 109, 8725, 115, 50, 80, 97, 107,
  80, 97, 77, 80, 97, 71, 80, 97,
  114, 97, 100, 114, 97, 100, 8725, 115,
  114, 97, 100, 8725, 115, 50, 112, 115,
  110, 115, 956, 115, 109, 115, 112, 86,
  110, 86, 956, 86, 109, 86, 107, 86,
  77, 86, 112, 87, 110, 87, 956, 87,
  109, 87, 107, 87, 77, 87, 107, 937,
  77, 937, 97, 46, 109, 46, 66, 113,
  99, 99, 99, 100, 67, 8725, 107, 103,
  67, 111, 46, 100, 66, 71, 121, 104,
  97, 72, 80, 105, 110, 75, 75, 75,
  77, 107, 116, 108, 109, 108, 110, 108,
  111, 103, 108, 120, 109, 98, 109, 105,
  108, 109, 111, 108, 80, 72, 112, 46,
  109, 46, 80, 80, 77, 80, 82, 115,
  114, 83, 118, 87, 98, 49, 26085, 50,
  26085, 51, 26085, 52, 26085, 53, 26085, 54,
  26085, 55, 26085, 56, 26085, 57, 26085, 49,
  48, 26085, 49, 49, 26085, 49, 50, 26085,
  49, 51, 26085, 49, 52, 26085, 49, 53,
  26085, 49, 54, 26085, 49, 55, 26085, 49,
  56, 26085, 49, 57, 26085, 50, 48, 26085,
  50, 49, 26085, 50, 50, 26085, 50, 51,
  26085, 50, 52, 26085, 50, 53, 26085, 50,
  54, 26085, 50, 55, 26085, 50, 56, 26085,
  50, 57, 26085, 51, 48, 26085, 51, 49,
  26085, 36554, 36040, 28369, 20018, 21477, 40860, 40860,
  22865, 37329, 21895, 22856, 25078, 30313, 32645, 34367,
  34746, 35064, 37007, 27138, 27931, 28889, 29662, 33853,
  37226, 39409, 20098, 21365, 27396, 29211, 34349, 40478,
  23888, 28651, 34253, 35172, 25289, 33240, 34847, 24266,
  26391, 28010, 29436, 37070, 20358, 20919, 21214, 25796,
  27347, 29200, 30439, 32769, 34310, 34396, 36335, 38706,
  39791, 40442, 30860, 31103, 32160, 33737, 37636, 40575,
  35542, 22751, 24324, 31840, 32894, 29282, 30922, 36034,
  38647, 22744, 23650, 27155, 28122, 28431, 32047, 32311,
  38475, 21202, 32907, 20956, 20940, 31260, 32190, 33777,
  38517, 35712, 25295, 27138, 35582, 20025, 23527, 24594,
  29575, 30064, 21271, 30971, 20415, 24489, 19981, 27852,
  25976, 32034, 21443, 22622, 30465, 33865, 35498, 27578,
  36784, 27784, 25342, 33509, 25504, 30053, 20142, 20841,
  20937, 26753, 31975, 33391, 35538, 37327, 21237, 21570,
  22899, 24300, 26053, 28670, 31018, 38317, 39530, 40599,
  40654, 21147, 26310, 27511, 36706, 24180, 24976, 25088,
  25754, 28451, 29001, 29833, 31178, 32244, 32879, 36646,
  34030, 36899, 37706, 21015, 21155, 21693, 28872, 35010,
  35498, 24265, 24565, 25467, 27566, 31806, 29557, 20196,
  22265, 23527, 23994, 24604, 29618, 29801, 32666, 32838,
  37428, 38646, 38728, 38936, 20363, 31150, 37300, 38584,
  24801, 20102, 20698, 23534, 23615, 26009, 27138, 29134,
  30274, 34044, 36988, 40845, 26248, 38446, 21129, 26491,
  26611, 27969, 28316, 29705, 30041, 30827, 32016, 39006,
  20845, 25134, 38520, 20523, 23833, 28138, 36650, 24459,
  24900, 26647, 29575, 38534, 21033, 21519, 23653, 26131,
  26446, 26792, 27877, 29702, 30178, 32633, 35023, 35041,
  37324, 38626, 21311, 28346, 21533, 29136, 29848, 34298,
  38563, 40023, 40607, 26519, 28107, 33256, 31435, 31520,
  31890, 29376, 28825, 35672, 20160, 33590, 21050, 20999,
  24230, 25299, 31958, 23429, 27934, 26292, 36667, 34892,
  38477, 35211, 24275, 20800, 21952, 22618, 26228, 20958,
  29482, 30410, 31036, 31070, 31077, 31119, 38742, 31934,
  32701, 34322, 35576, 36920, 37117, 39151, 39164, 39208,
  40372, 20398, 20711, 20813, 21193, 21220, 21329, 21917,
  22022, 22120, 22592, 22696, 23652, 23662, 24724, 24936,
  24974, 25074, 25935, 26082, 26257, 26757, 28023, 28186,
  28450, 29038, 29227, 29730, 30865, 31038, 31049, 31048,
  31056, 31062, 31069, 31117, 31118, 31296, 31361, 31680,
  32244, 32265, 32321, 32626, 32773, 33261, 33401, 33401,
  33879, 35088, 35222, 35585, 35641, 36051, 36104, 36790,
  36920, 38627, 38911, 38971, 102, 102, 102, 105,
  102, 108, 102, 102, 105, 102, 102, 108,
  115, 116, 115, 116, 1396, 1398, 1396, 1381,
  1396, 1387, 1406, 1398, 1396, 1389, 1497, 1460,
  1522, 1463, 1506, 1488, 1491, 1492, 1499, 1500,
  1501, 1512, 1514, 43, 1513, 1473, 1513, 1474,
  1513, 1468, 1473, 1513, 1468, 1474, 1488, 1463,
  1488, 1464, 1488, 1468, 1489, 1468, 1490, 1468,
  1491, 1468, 1492, 1468, 1493, 1468, 1494, 1468,
  1496, 1468, 1497, 1468, 1498, 1468, 1499, 1468,
  1500, 1468, 1502, 1468, 1504, 1468, 1505, 1468,
  1507, 1468, 1508, 1468, 1510, 1468, 1511, 1468,
  1512, 1468, 1513, 1468, 1514, 1468, 1493, 1465,
  1489, 1471, 1499, 1471, 1508, 1471, 1488, 1500,
  1649, 1649, 1659, 1659, 1659, 1659, 1662, 1662,
  1662, 1662, 1664, 1664, 1664, 1664, 1658, 1658,
  1658, 1658, 1663, 1663, 1663, 1663, 1657, 1657,
  1657, 1657, 1700, 1700, 1700, 1700, 1702, 1702,
  1702, 1702, 1668, 1668, 1668, 1668, 1667, 1667,
  1667, 1667, 1670, 1670, 1670, 1670, 1671, 1671,
  1671, 1671, 1677, 1677, 1676, 1676, 1678, 1678,
  1672, 1672, 1688, 1688, 1681, 1681, 1705, 1705,
  1705, 1705, 1711, 1711, 1711, 1711, 1715, 1715,
  1715, 1715, 1713, 1713, 1713, 1713, 1722, 1722,
  1723, 1723, 1723, 1723, 1749, 1620, 1749, 1620,
  1729, 1729, 1729, 1729, 1726, 1726, 1726, 1726,
  1746, 1746, 1746, 1620, 1746, 1620, 1709, 1709,
  1709, 1709, 1735, 1735, 1734, 1734, 1736, 1736,
  1735, 1652, 1739, 1739, 1733, 1733, 1737, 1737,
  1744, 1744, 1744, 1744, 1609, 1609, 1610, 1620,
  1575, 1610, 1620, 1575, 1610, 1620, 1749, 1610,
  1620, 1749, 1610, 1620, 1608, 1610, 1620, 1608,
  1610, 1620, 1735, 1610, 1620, 1735, 1610, 1620,
  1734, 1610, 1620, 1734, 1610, 1620, 1736, 1610,
  1620, 1736, 1610, 1620, 1744, 1610, 1620, 1744,
  1610, 1620, 1744, 1610, 1620, 1609, 1610, 1620,
  1609, 1610, 1620, 1609, 1740, 1740, 1740, 1740,
  1610, 1620, 1580, 1610, 1620, 1581, 1610, 1620,
  1605, 1610, 1620, 1609, 1610, 1620, 1610, 1576,
  1580, 1576, 1581, 1576, 1582, 1576, 1605, 1576,
  1609, 1576, 1610, 1578, 1580, 1578, 1581, 1578,
  1582, 1578, 1605, 1578, 1609, 1578, 1610, 1579,
  1580, 1579, 1605, 1579, 1609, 1579, 1610, 1580,
  1581, 1580, 1605, 1581, 1580, 1581, 1605, 1582,
  1580, 1582, 1581, 1582, 1605, 1587, 1580, 1587,
  1581, 1587, 1582, 1587, 1605, 1589, 1581, 1589,
  1605, 1590, 1580, 1590, 1581, 1590, 1582, 1590,
  1605, 1591, 1581, 1591, 1605, 1592, 1605, 1593,
  1580, 1593, 1605, 1594, 1580, 1594, 1605, 1601,
  1580, 1601, 1581, 1601, 1582, 1601, 1605, 1601,
  1609, 1601, 1610, 1602, 1581, 1602, 1605, 1602,
  1609, 1602, 1610, 1603, 1575, 1603, 1580, 1603,
  1581, 1603, 1582, 1603, 1604, 1603, 1605, 1603,
  1609, 1603, 1610, 1604, 1580, 1604, 1581, 1604,
  1582, 1604, 1605, 1604, 1609, 1604, 1610, 1605,
  1580, 1605, 1581, 1605, 1582, 1605, 1605, 1605,
  1609, 1605, 1610, 1606, 1580, 1606, 1581, 1606,
  1582, 1606, 1605, 1606, 1609, 1606, 1610, 1607,
  1580, 1607, 1605, 1607, 1609, 1607, 1610, 1610,
  1580, 1610, 1581, 1610, 1582, 1610, 1605, 1610,
  1609, 1610, 1610, 1584, 1648, 1585, 1648, 1609,
  1648, 32, 1612, 1617, 32, 1613, 1617, 32,
  1614, 1617, 32, 1615, 1617, 32, 1616, 1617,
  32, 1617, 1648, 1610, 1620, 1585, 1610, 1620,
  1586, 1610, 1620, 1605, 1610, 1620, 1606, 1610,
  1620, 1609, 1610, 1620, 1610, 1576, 1585, 1576,
  1586, 1576, 1605, 1576, 1606, 1576, 1609, 1576,
  1610, 1578, 1585, 1578, 1586, 1578, 1605, 1578,
  1606, 1578, 1609, 1578, 1610, 1579, 1585, 1579,
  1586, 1579, 1605, 1579, 1606, 1579, 1609, 1579,
  1610, 1601, 1609, 1601, 1610, 1602, 1609, 1602,
  1610, 1603, 1575, 1603, 1604, 1603, 1605, 1603,
  1609, 1603, 1610, 1604, 1605, 1604, 1609, 1604,
  1610, 1605, 1575, 1605, 1605, 1606, 1585, 1606,
  1586, 1606, 1605, 1606, 1606, 1606, 1609, 1606,
  1610, 1609, 1648, 1610, 1585, 1610, 1586, 1610,
  1605, 1610, 1606, 1610, 1609, 1610, 1610, 1610,
  1620, 1580, 1610, 1620, 1581, 1610, 1620, 1582,
  1610, 1620, 1605, 1610, 1620, 1607, 1576, 1580,
  1576, 1581, 1576, 1582, 1576, 1605, 1576, 1607,
  1578, 1580, 1578, 1581, 1578, 1582, 1578, 1605,
  1578, 1607, 1579, 1605, 1580, 1581, 1580, 1605,
  1581, 1580, 1581, 1605, 1582, 1580, 1582, 1605,
  1587, 1580, 1587, 1581, 1587, 1582, 1587, 1605,
  1589, 1581, 1589, 1582, 1589, 1605, 1590, 1580,
  1590, 1581, 1590, 1582, 1590, 1605, 1591, 1581,
  1592, 1605, 1593, 1580, 1593, 1605, 1594, 1580,
  1594, 1605, 1601, 1580, 1601, 1581, 1601, 1582,
  1601, 1605, 1602, 1581, 1602, 1605, 1603, 1580,
  1603, 1581, 1603, 1582, 1603, 1604, 1603, 1605,
  1604, 1580, 1604, 1581, 1604, 1582, 1604, 1605,
  1604, 1607, 1605, 1580, 1605, 1581, 1605, 1582,
  1605, 1605, 1606, 1580, 1606, 1581, 1606, 1582,
  1606, 1605, 1606, 1607, 1607, 1580, 1607, 1605,
  1607, 1648, 1610, 1580, 1610, 1581, 1610, 1582,
  1610, 1605, 1610, 1607, 1610, 1620, 1605, 1610,
  1620, 1607, 1576, 1605, 1576, 1607, 1578, 1605,
  1578, 1607, 1579, 1605, 1579, 1607, 1587, 1605,
  1587, 1607, 1588, 1605, 1588, 1607, 1603, 1604,
  1603, 1605, 1604, 1605, 1606, 1605, 1606, 1607,
  1610, 1605, 1610, 1607, 1600, 1614, 1617, 1600,
  1615, 1617, 1600, 1616, 1617, 1591, 1609, 1591,
  1610, 1593, 1609, 1593, 1610, 1594, 1609, 1594,
  1610, 1587, 1609, 1587, 1610, 1588, 1609, 1588,
  1610, 1581, 1609, 1581, 1610, 1580, 1609, 1580,
  1610, 1582, 1609, 1582, 1610, 1589, 1609, 1589,
  1610, 1590, 1609, 1590, 1610, 1588, 1580, 1588,
  1581, 1588, 1582, 1588, 1605, 1588, 1585, 1587,
  1585, 1589, 1585, 1590, 1585, 1591, 1609, 1591,
  1610, 1593, 1609, 1593, 1610, 1594, 1609, 1594,
  1610, 1587, 1609, 1587, 1610, 1588, 1609, 1588,
  1610, 1581, 1609, 1581, 1610, 1580, 1609, 1580,
  1610, 1582, 1609, 1582, 1610, 1589, 1609, 1589,
  1610, 1590, 1609, 1590, 1610, 1588, 1580, 1588,
  1581, 1588, 1582, 1588, 1605, 1588, 1585, 1587,
  1585, 1589, 1585, 1590, 1585, 1588, 1580, 1588,
  1581, 1588, 1582, 1588, 1605, 1587, 1607, 1588,
  1607, 1591, 1605, 1587, 1580, 1587, 1581, 1587,
  1582, 1588, 1580, 1588, 1581, 1588, 1582, 1591,
  1605, 1592, 1605, 1575, 1611, 1575, 1611, 1578,
  1580, 1605, 1578, 1581, 1580, 1578, 1581, 1580,
  1578, 1581, 1605, 1578, 1582, 1605, 1578, 1605,
  1580, 1578, 1605, 1581, 1578, 1605, 1582, 1580,
  1605, 1581, 1580, 1605, 1581, 1581, 1605, 1610,
  1581, 1605, 1609, 1587, 1581, 1580, 1587, 1580,
  1581, 1587, 1580, 1609, 1587, 1605, 1581, 1587,
  1605, 1581, 1587, 1605, 1580, 1587, 1605, 1605,
  1587, 1605, 1605, 1589, 1581, 1581, 1589, 1581,
  1581, 1589, 1605, 1605, 1588, 1581, 1605, 1588,
  1581, 1605, 1588, 1580, 1610, 1588, 1605, 1582,
  1588, 1605, 1582, 1588, 1605, 1605, 1588, 1605,
  1605, 1590, 1581, 1609, 1590, 1582, 1605, 1590,
  1582, 1605, 1591, 1605, 1581, 1591, 1605, 1581,
  1591, 1605, 1605, 1591, 1605, 1610, 1593, 1580,
  1605, 1593, 1605, 1605, 1593, 1605, 1605, 1593,
  1605, 1609, 1594, 1605, 1605, 1594, 1605, 1610,
  1594, 1605, 1609, 1601, 1582, 1605, 1601, 1582,
  1605, 1602, 1605, 1581, 1602, 1605, 1605, 1604,
  1581, 1605, 1604, 1581, 1610, 1604, 1581, 1609,
  1604, 1580, 1580, 1604, 1580, 1580, 1604, 1582,
  1605, 1604, 1582, 1605, 1604, 1605, 1581, 1604,
  1605, 1581, 1605, 1581, 1580, 1605, 1581, 1605,
  1605, 1581, 1610, 1605, 1580, 1581, 1605, 1580,
  1605, 1605, 1582, 1580, 1605, 1582, 1605, 1605,
  1580, 1582, 1607, 1605, 1580, 1607, 1605, 1605,
  1606, 1581, 1605, 1606, 1581, 1609, 1606, 1580,
  1605, 1606, 1580, 1605, 1606, 1580, 1609, 1606,
  1605, 1610, 1606, 1605, 1609, 1610, 1605, 1605,
  1610, 1605, 1605, 1576, 1582, 1610, 1578, 1580,
  1610, 1578, 1580, 1609, 1578, 1582, 1610, 1578,
  1582, 1609, 1578, 1605, 1610, 1578, 1605, 1609,
  1580, 1605, 1610, 1580, 1581, 1609, 1580, 1605,
  1609, 1587, 1582, 1609, 1589, 1581, 1610, 1588,
  1581, 1610, 1590, 1581, 1610, 1604, 1580, 1610,
  1604, 1605, 1610, 1610, 1581, 1610, 1610, 1580,
  1610, 1610, 1605, 1610, 1605, 1605, 1610, 1602,
  1605, 1610, 1606, 1581, 1610, 1602, 1605, 1581,
  1604, 1581, 1605, 1593, 1605, 1610, 1603, 1605,
  1610, 1606, 1580, 1581, 1605, 1582, 1610, 1604,
  1580, 1605, 1603, 1605, 1605, 1604, 1580, 1605,
  1606, 1580, 1581, 1580, 1581, 1610, 1581, 1580,
  1610, 1605, 1580, 1610, 1601, 1605, 1610, 1576,
  1581, 1610, 1603, 1605, 1605, 1593, 1580, 1605,
  1589, 1605, 1605, 1587, 1582, 1610, 1606, 1580,
  1610, 1589, 1604, 1746, 1602, 1604, 1746, 1575,
  1604, 1604, 1607, 1575, 1603, 1576, 1585, 1605,
  1581, 1605, 1583, 1589, 1604, 1593, 1605, 1585,
  1587, 1608, 1604, 1593, 1604, 1610, 1607, 1608,
  1587, 1604, 1605, 1589, 1604, 1609, 1589, 1604,
  1609, 32, 1575, 1604, 1604, 1607, 32, 1593,
  1604, 1610, 1607, 32, 1608, 1587, 1604, 1605,
  1580, 1604, 32, 1580, 1604, 1575, 1604, 1607,
  1585, 1740, 1575, 1604, 46, 46, 8212, 8211,
  95, 95, 40, 41, 123, 125, 12308, 12309,
  12304, 12305, 12298, 12299, 12296, 12297, 12300, 12301,
  12302, 12303, 32, 773, 32, 773, 32, 773,
  32, 773, 95, 95, 95, 44, 12289, 46,
  59, 58, 63, 33, 8212, 40, 41, 123,
  125, 12308, 12309, 35, 38, 42, 43, 45,
  60, 62, 61, 92, 36, 37, 64, 32,
  1611, 1600, 1611, 32, 1612, 32, 1613, 32,
  1614, 1600, 1614, 32, 1615, 1600, 1615, 32,
  1616, 1600, 1616, 32, 1617, 1600, 1617, 32,
  1618, 1600, 1618, 1569, 1575, 1619, 1575, 1619,
  1575, 1620, 1575, 1620, 1608, 1620, 1608, 1620,
  1575, 1621, 1575, 1621, 1610, 1620, 1610, 1620,
  1610, 1620, 1610, 1620, 1575, 1575, 1576, 1576,
  1576, 1576, 1577, 1577, 1578, 1578, 1578, 1578,
  1579, 1579, 1579, 1579, 1580, 1580, 1580, 1580,
  1581, 1581, 1581, 1581, 1582, 1582, 1582, 1582,
  1583, 1583, 1584, 1584, 1585, 1585, 1586, 1586,
  1587, 1587, 1587, 1587, 1588, 1588, 1588, 1588,
  1589, 1589, 1589, 1589, 1590, 1590, 1590, 1590,
  1591, 1591, 1591, 1591, 1592, 1592, 1592, 1592,
  1593, 1593, 1593, 1593, 1594, 1594, 1594, 1594,
  1601, 1601, 1601, 1601, 1602, 1602, 1602, 1602,
  1603, 1603, 1603, 1603, 1604, 1604, 1604, 1604,
  1605, 1605, 1605, 1605, 1606, 1606, 1606, 1606,
  1607, 1607, 1607, 1607, 1608, 1608, 1609, 1609,
  1610, 1610, 1610, 1610, 1604, 1575, 1619, 1604,
  1575, 1619, 1604, 1575, 1620, 1604, 1575, 1620,
  1604, 1575, 1621, 1604, 1575, 1621, 1604, 1575,
  1604, 1575, 33, 34, 35, 36, 37, 38,
  39, 40, 41, 42, 43, 44, 45, 46,
  47, 48, 49, 50, 51, 52, 53, 54,
  55, 56, 57, 58, 59, 60, 61, 62,
  63, 64, 65, 66, 67, 68, 69, 70,
  71, 72, 73, 74, 75, 76, 77, 78,
  79, 80, 81, 82, 83, 84, 85, 86,
  87, 88, 89, 90, 91, 92, 93, 94,
  95, 96, 97, 98, 99, 100, 101, 102,
  103, 104, 105, 106, 107, 108, 109, 110,
  111, 112, 113, 114, 115, 116, 117, 118,
  119, 120, 121, 122, 123, 124, 125, 126,
  10629, 10630, 12290, 12300, 12301, 12289, 12539, 12530,
  12449, 12451, 12453, 12455, 12457, 12515, 12517, 12519,
  12483, 12540, 12450, 12452, 12454, 12456, 12458, 12459,
  12461, 12463, 12465, 12467, 12469, 12471, 12473, 12475,
  12477, 12479, 12481, 12484, 12486, 12488, 12490, 12491,
  12492, 12493, 12494, 12495, 12498, 12501, 12504, 12507,
  12510, 12511, 12512, 12513, 12514, 12516, 12518, 12520,
  12521, 12522, 12523, 12524, 12525, 12527, 12531, 12441,
  12442, 4448, 4352, 4353, 4522, 4354, 4524, 4525,
  4355, 4356, 4357, 4528, 4529, 4530, 4531, 4532,
  4533, 4378, 4358, 4359, 4360, 4385, 4361, 4362,
  4363, 4364, 4365, 4366, 4367, 4368, 4369, 4370,
  4449, 4450, 4451, 4452, 4453, 4454, 4455, 4456,
  4457, 4458, 4459, 4460, 4461, 4462, 4463, 4464,
  4465, 4466, 4467, 4468, 4469, 162, 163, 172,
  32, 772, 166, 165, 8361, 9474, 8592, 8593,
  8594, 8595, 9632, 9675, 119127, 119141, 119128, 119141,
  119128, 119141, 119150, 119128, 119141, 119151, 119128, 119141,
  119152, 119128, 119141, 119153, 119128, 119141, 119154, 119225,
  119141, 119226, 119141, 119225, 119141, 119150, 119226, 119141,
  119150, 119225, 119141, 119151, 119226, 119141, 119151, 65,
  66, 67, 68, 69, 70, 71, 72, 73,
  74, 75, 76, 77, 78, 79, 80, 81,
  82, 83, 84, 85, 86, 87, 88, 89,
  90, 97, 98, 99, 100, 101, 102, 103,
  104, 105, 106, 107, 108, 109, 110, 111,
  112, 113, 114, 115, 116, 117, 118, 119,
  120, 121, 122, 65, 66, 67, 68, 69,
  70, 71, 72, 73, 74, 75, 76, 77,
  78, 79, 80, 81, 82, 83, 84, 85,
  86, 87, 88, 89, 90, 97, 98, 99,
  100, 101, 102, 103, 105, 106, 107, 108,
  109, 110, 111, 112, 113, 114, 115, 116,
  117, 118, 119, 120, 121, 122, 65, 66,
  67, 68, 69, 70, 71, 72, 73, 74,
  75, 76, 77, 78, 79, 80, 81, 82,
  83, 84, 85, 86, 87, 88, 89, 90,
  97, 98, 99, 100, 101, 102, 103, 104,
  105, 106, 107, 108, 109, 110, 111, 112,
  113, 114, 115, 116, 117, 118, 119, 120,
  121, 122, 65, 67, 68, 71, 74, 75,
  78, 79, 80, 81, 83, 84, 85, 86,
  87, 88, 89, 90, 97, 98, 99, 100,
  102, 104, 105, 106, 107, 109, 110, 112,
  113, 114, 115, 116, 117, 118, 119, 120,
  121, 122, 65, 66, 67, 68, 69, 70,
  71, 72, 73, 74, 75, 76, 77, 78,
  79, 80, 81, 82, 83, 84, 85, 86,
  87, 88, 89, 90, 97, 98, 99, 100,
  101, 102, 103, 104, 105, 106, 107, 108,
  109, 110, 111, 112, 113, 114, 115, 116,
  117, 118, 119, 120, 121, 122, 65, 66,
  68, 69, 70, 71, 74, 75, 76, 77,
  78, 79, 80, 81, 83, 84, 85, 86,
  87, 88, 89, 97, 98, 99, 100, 101,
  102, 103, 104, 105, 106, 107, 108, 109,
  110, 111, 112, 113, 114, 115, 116, 117,
  118, 119, 120, 121, 122, 65, 66, 68,
  69, 70, 71, 73, 74, 75, 76, 77,
  79, 83, 84, 85, 86, 87, 88, 89,
  97, 98, 99, 100, 101, 102, 103, 104,
  105, 106, 107, 108, 109, 110, 111, 112,
  113, 114, 115, 116, 117, 118, 119, 120,
  121, 122, 65, 66, 67, 68, 69, 70,
  71, 72, 73, 74, 75, 76, 77, 78,
  79, 80, 81, 82, 83, 84, 85, 86,
  87, 88, 89, 90, 97, 98, 99, 100,
  101, 102, 103, 104, 105, 106, 107, 108,
  109, 110, 111, 112, 113, 114, 115, 116,
  117, 118, 119, 120, 121, 122, 65, 66,
  67, 68, 69, 70, 71, 72, 73, 74,
  75, 76, 77, 78, 79, 80, 81, 82,
  83, 84, 85, 86, 87, 88, 89, 90,
  97, 98, 99, 100, 101, 102, 103, 104,
  105, 106, 107, 108, 109, 110, 111, 112,
  113, 114, 115, 116, 117, 118, 119, 120,
  121, 122, 65, 66, 67, 68, 69, 70,
  71, 72, 73, 74, 75, 76, 77, 78,
  79, 80, 81, 82, 83, 84, 85, 86,
  87, 88, 89, 90, 97, 98, 99, 100,
  101, 102, 103, 104, 105, 106, 107, 108,
  109, 110, 111, 112, 113, 114, 115, 116,
  117, 118, 119, 120, 121, 122, 65, 66,
  67, 68, 69, 70, 71, 72, 73, 74,
  75, 76, 77, 78, 79, 80, 81, 82,
  83, 84, 85, 86, 87, 88, 89, 90,
  97, 98, 99, 100, 101, 102, 103, 104,
  105, 106, 107, 108, 109, 110, 111, 112,
  113, 114, 115, 116, 117, 118, 119, 120,
  121, 122, 65, 66, 67, 68, 69, 70,
  71, 72, 73, 74, 75, 76, 77, 78,
  79, 80, 81, 82, 83, 84, 85, 86,
  87, 88, 89, 90, 97, 98, 99, 100,
  101, 102, 103, 104, 105, 106, 107, 108,
  109, 110, 111, 112, 113, 114, 115, 116,
  117, 118, 119, 120, 121, 122, 65, 66,
  67, 68, 69, 70, 71, 72, 73, 74,
  75, 76, 77, 78, 79, 80, 81, 82,
  83, 84, 85, 86, 87, 88, 89, 90,
  97, 98, 99, 100, 101, 102, 103, 104,
  105, 106, 107, 108, 109, 110, 111, 112,
  113, 114, 115, 116, 117, 118, 119, 120,
  121, 122, 913, 914, 915, 916, 917, 918,
  919, 920, 921, 922, 923, 924, 925, 926,
  927, 928, 929, 920, 931, 932, 933, 934,
  935, 936, 937, 8711, 945, 946, 947, 948,
  949, 950, 951, 952, 953, 954, 955, 956,
  957, 958, 959, 960, 961, 962, 963, 964,
  965, 966, 967, 968, 969, 8706, 949, 952,
  954, 966, 961, 960, 913, 914, 915, 916,
  917, 918, 919, 920, 921, 922, 923, 924,
  925, 926, 927, 928, 929, 920, 931, 932,
  933, 934, 935, 936, 937, 8711, 945, 946,
  947, 948, 949, 950, 951, 952, 953, 954,
  955, 956, 957, 958, 959, 960, 961, 962,
  963, 964, 965, 966, 967, 968, 969, 8706,
  949, 952, 954, 966, 961, 960, 913, 914,
  915, 916, 917, 918, 919, 920, 921, 922,
  923, 924, 925, 926, 927, 928, 929, 920,
  931, 932, 933, 934, 935, 936, 937, 8711,
  945, 946, 947, 948, 949, 950, 951, 952,
  953, 954, 955, 956, 957, 958, 959, 960,
  961, 962, 963, 964, 965, 966, 967, 968,
  969, 8706, 949, 952, 954, 966, 961, 960,
  913, 914, 915, 916, 917, 918, 919, 920,
  921, 922, 923, 924, 925, 926, 927, 928,
  929, 920, 931, 932, 933, 934, 935, 936,
  937, 8711, 945, 946, 947, 948, 949, 950,
  951, 952, 953, 954, 955, 956, 957, 958,
  959, 960, 961, 962, 963, 964, 965, 966,
  967, 968, 969, 8706, 949, 952, 954, 966,
  961, 960, 913, 914, 915, 916, 917, 918,
  919, 920, 921, 922, 923, 924, 925, 926,
  927, 928, 929, 920, 931, 932, 933, 934,
  935, 936, 937, 8711, 945, 946, 947, 948,
  949, 950, 951, 952, 953, 954, 955, 956,
  957, 958, 959, 960, 961, 962, 963, 964,
  965, 966, 967, 968, 969, 8706, 949, 952,
  954, 966, 961, 960, 48, 49, 50, 51,
  52, 53, 54, 55, 56, 57, 48, 49,
  50, 51, 52, 53, 54, 55, 56, 57,
  48, 49, 50, 51, 52, 53, 54, 55,
  56, 57, 48, 49, 50, 51, 52, 53,
  54, 55, 56, 57, 48, 49, 50, 51,
  52, 53, 54, 55, 56, 57, 20029, 20024,
  20033, 131362, 20320, 20398, 20411, 20482, 20602, 20633,
  20711, 20687, 13470, 132666, 20813, 20820, 20836, 20855,
  132380, 13497, 20839, 20877, 132427, 20887, 20900, 20172,
  20908, 20917, 168415, 20981, 20995, 13535, 21051, 21062,
  21106, 21111, 13589, 21191, 21193, 21220, 21242, 21253,
  21254, 21271, 21321, 21329, 21338, 21363, 21373, 21375,
  21375, 21375, 133676, 28784, 21450, 21471, 133987, 21483,
  21489, 21510, 21662, 21560, 21576, 21608, 21666, 21750,
  21776, 21843, 21859, 21892, 21892, 21913, 21931, 21939,
  21954, 22294, 22022, 22295, 22097, 22132, 20999, 22766,
  22478, 22516, 22541, 22411, 22578, 22577, 22700, 136420,
  22770, 22775, 22790, 22810, 22818, 22882, 136872, 136938,
  23020, 23067, 23079, 23000, 23142, 14062, 136042, 23304,
  23358, 23358, 137672, 23491, 23512, 23527, 23539, 138008,
  23551, 23558, 24371, 23586, 14209, 23648, 23662, 23744,
  23693, 138724, 23875, 138726, 23918, 23915, 23932, 24033,
  24034, 14383, 24061, 24104, 24125, 24169, 14434, 139651,
  14460, 24240, 24243, 24246, 24266, 172946, 24318, 140081,
  140081, 33281, 24354, 24354, 14535, 144056, 156122, 24418,
  24427, 14563, 24474, 24525, 24535, 24569, 24705, 14650,
  14620, 24724, 141012, 24775, 24904, 24908, 24910, 24908,
  24954, 24974, 25010, 24996, 25007, 25054, 25074, 25078,
  25104, 25115, 25181, 25265, 25300, 25424, 142092, 25405,
  25340, 25448, 25475, 25572, 142321, 25634, 25541, 25513,
  14894, 25705, 25726, 25757, 25719, 14956, 25935, 25964,
  143370, 26083, 26360, 26185, 15129, 26257, 15112, 15076,
  20882, 20885, 26368, 26268, 32941, 17369, 26391, 26395,
  26401, 26462, 26451, 144323, 15177, 26618, 26501, 26706,
  26757, 144493, 26766, 26655, 26900, 15261, 26946, 27043,
  27114, 27304, 145059, 27355, 15384, 27425, 145575, 27476,
  15438, 27506, 27551, 27578, 27579, 146061, 138507, 146170,
  27726, 146620, 27839, 27853, 27751, 27926, 27966, 28023,
  27969, 28009, 28024, 28037, 146718, 27956, 28207, 28270,
  15667, 28363, 28359, 147153, 28153, 28526, 147294, 147342,
  28614, 28729, 28702, 28699, 15766, 28746, 28797, 28791,
  28845, 132389, 28997, 148067, 29084, 17323, 29224, 29237,
  29264, 149000, 29312, 29333, 149301, 149524, 29562, 29579,
  16044, 29605, 16056, 16056, 29767, 29788, 29809, 29829,
  29898, 16155, 29988, 150582, 30014, 150674, 30064, 139679,
  30224, 151457, 151480, 151620, 16380, 16392, 30452, 151795,
  151794, 151833, 151859, 30494, 30495, 30495, 30538, 16441,
  30603, 16454, 16534, 152605, 30798, 30860, 30924, 16611,
  153126, 31062, 153242, 153285, 31119, 31211, 16687, 31296,
  31306, 31311, 153980, 154279, 154279, 31406, 16898, 154539,
  31686, 31689, 16935, 154752, 31954, 17056, 31976, 31971,
  32000, 155526, 32099, 17153, 32199, 32258, 32325, 17204,
  156200, 156231, 17241, 156377, 32634, 156478, 32661, 32762,
  32773, 156890, 156963, 32864, 157096, 32880, 144223, 17365,
  32946, 33027, 17419, 33086, 23221, 157607, 157621, 144275,
  144284, 33281, 33284, 36766, 17515, 33425, 33419, 33437,
  21171, 33457, 33459, 33469, 33510, 158524, 33509, 33565,
  33635, 33709, 33571, 33725, 33767, 33879, 33619, 33738,
  33740, 33756, 158774, 159083, 158933, 17707, 34033, 34035,
  34070, 160714, 34148, 159532, 17757, 17761, 159665, 159954,
  17771, 34384, 34396, 34407, 34409, 34473, 34440, 34574,
  34530, 34681, 34600, 34667, 34694, 19799, 34785, 34817,
  17913, 34912, 34915, 161383, 35031, 35038, 17973, 35066,
  13499, 161966, 162150, 18110, 18119, 35488, 35565, 35722,
  35925, 162984, 36011, 36033, 36123, 36215, 163631, 133124,
  36299, 36284, 36336, 133342, 36564, 36664, 165330, 165357,
  37012, 37105, 37137, 165678, 37147, 37432, 37591, 37592,
  37500, 37881, 37909, 166906, 38283, 18837, 38327, 167287,
  18918, 38595, 23986, 38691, 168261, 168474, 19054, 19062,
  38880, 168970, 19122, 169110, 38923, 38923, 38953, 169398,
  39138, 19251, 39209, 39335, 39362, 39422, 19406, 170800,
  39698, 40000, 40189, 19662, 19693, 40295, 172238, 19704,
  172293, 172558, 172689, 40635, 19798, 40697, 40702, 40709,
  40719, 40726, 40763, 173568
};

c_global static const krb5_ui_4 _uccmcl_size = 489;

c_global static const krb5_ui_4 _uccmcl_nodes[489] = {
  768, 788, 230, 789, 789, 232, 790, 793,
  220, 794, 794, 232, 795, 795, 216, 796,
  800, 220, 801, 802, 202, 803, 806, 220,
  807, 808, 202, 809, 819, 220, 820, 824,
  1, 825, 828, 220, 829, 836, 230, 837,
  837, 240, 838, 838, 230, 839, 841, 220,
  842, 844, 230, 845, 846, 220, 864, 865,
  234, 866, 866, 233, 867, 879, 230, 1155,
  1158, 230, 1425, 1425, 220, 1426, 1429, 230,
  1430, 1430, 220, 1431, 1433, 230, 1434, 1434,
  222, 1435, 1435, 220, 1436, 1441, 230, 1443,
  1447, 220, 1448, 1449, 230, 1450, 1450, 220,
  1451, 1452, 230, 1453, 1453, 222, 1454, 1454,
  228, 1455, 1455, 230, 1456, 1456, 10, 1457,
  1457, 11, 1458, 1458, 12, 1459, 1459, 13,
  1460, 1460, 14, 1461, 1461, 15, 1462, 1462,
  16, 1463, 1463, 17, 1464, 1464, 18, 1465,
  1465, 19, 1467, 1467, 20, 1468, 1468, 21,
  1469, 1469, 22, 1471, 1471, 23, 1473, 1473,
  24, 1474, 1474, 25, 1476, 1476, 230, 1611,
  1611, 27, 1612, 1612, 28, 1613, 1613, 29,
  1614, 1614, 30, 1615, 1615, 31, 1616, 1616,
  32, 1617, 1617, 33, 1618, 1618, 34, 1619,
  1620, 230, 1621, 1621, 220, 1648, 1648, 35,
  1750, 1756, 230, 1759, 1762, 230, 1763, 1763,
  220, 1764, 1764, 230, 1767, 1768, 230, 1770,
  1770, 220, 1771, 1772, 230, 1773, 1773, 220,
  1809, 1809, 36, 1840, 1840, 230, 1841, 1841,
  220, 1842, 1843, 230, 1844, 1844, 220, 1845,
  1846, 230, 1847, 1849, 220, 1850, 1850, 230,
  1851, 1852, 220, 1853, 1853, 230, 1854, 1854,
  220, 1855, 1857, 230, 1858, 1858, 220, 1859,
  1859, 230, 1860, 1860, 220, 1861, 1861, 230,
  1862, 1862, 220, 1863, 1863, 230, 1864, 1864,
  220, 1865, 1866, 230, 2364, 2364, 7, 2381,
  2381, 9, 2385, 2385, 230, 2386, 2386, 220,
  2387, 2388, 230, 2492, 2492, 7, 2509, 2509,
  9, 2620, 2620, 7, 2637, 2637, 9, 2748,
  2748, 7, 2765, 2765, 9, 2876, 2876, 7,
  2893, 2893, 9, 3021, 3021, 9, 3149, 3149,
  9, 3157, 3157, 84, 3158, 3158, 91, 3277,
  3277, 9, 3405, 3405, 9, 3530, 3530, 9,
  3640, 3641, 103, 3642, 3642, 9, 3656, 3659,
  107, 3768, 3769, 118, 3784, 3787, 122, 3864,
  3865, 220, 3893, 3893, 220, 3895, 3895, 220,
  3897, 3897, 216, 3953, 3953, 129, 3954, 3954,
  130, 3956, 3956, 132, 3962, 3965, 130, 3968,
  3968, 130, 3970, 3971, 230, 3972, 3972, 9,
  3974, 3975, 230, 4038, 4038, 220, 4151, 4151,
  7, 4153, 4153, 9, 5908, 5908, 9, 5940,
  5940, 9, 6098, 6098, 9, 6313, 6313, 228,
  8400, 8401, 230, 8402, 8403, 1, 8404, 8407,
  230, 8408, 8410, 1, 8411, 8412, 230, 8417,
  8417, 230, 8421, 8422, 1, 8423, 8423, 230,
  8424, 8424, 220, 8425, 8425, 230, 8426, 8426,
  1, 12330, 12330, 218, 12331, 12331, 228, 12332,
  12332, 232, 12333, 12333, 222, 12334, 12335, 224,
  12441, 12442, 8, 64286, 64286, 26, 65056, 65059,
  230, 119141, 119142, 216, 119143, 119145, 1, 119149,
  119149, 226, 119150, 119154, 216, 119163, 119170, 220,
  119173, 119177, 230, 119178, 119179, 220, 119210, 119213,
  230
};

c_global static const krb5_ui_4 _ucnum_size = 1066;

c_global static const krb5_ui_4 _ucnum_nodes[1066] = {
  48, 0, 49, 2, 50, 4, 51, 6,
  52, 8, 53, 10, 54, 12, 55, 14,
  56, 16, 57, 18, 178, 4, 179, 6,
  185, 2, 188, 20, 189, 22, 190, 24,
  1632, 0, 1633, 2, 1634, 4, 1635, 6,
  1636, 8, 1637, 10, 1638, 12, 1639, 14,
  1640, 16, 1641, 18, 1776, 0, 1777, 2,
  1778, 4, 1779, 6, 1780, 8, 1781, 10,
  1782, 12, 1783, 14, 1784, 16, 1785, 18,
  2406, 0, 2407, 2, 2408, 4, 2409, 6,
  2410, 8, 2411, 10, 2412, 12, 2413, 14,
  2414, 16, 2415, 18, 2534, 0, 2535, 2,
  2536, 4, 2537, 6, 2538, 8, 2539, 10,
  2540, 12, 2541, 14, 2542, 16, 2543, 18,
  2548, 2, 2549, 4, 2550, 6, 2551, 8,
  2553, 26, 2662, 0, 2663, 2, 2664, 4,
  2665, 6, 2666, 8, 2667, 10, 2668, 12,
  2669, 14, 2670, 16, 2671, 18, 2790, 0,
  2791, 2, 2792, 4, 2793, 6, 2794, 8,
  2795, 10, 2796, 12, 2797, 14, 2798, 16,
  2799, 18, 2918, 0, 2919, 2, 2920, 4,
  2921, 6, 2922, 8, 2923, 10, 2924, 12,
  2925, 14, 2926, 16, 2927, 18, 3047, 2,
  3048, 4, 3049, 6, 3050, 8, 3051, 10,
  3052, 12, 3053, 14, 3054, 16, 3055, 18,
  3056, 28, 3057, 30, 3058, 32, 3174, 0,
  3175, 2, 3176, 4, 3177, 6, 3178, 8,
  3179, 10, 3180, 12, 3181, 14, 3182, 16,
  3183, 18, 3302, 0, 3303, 2, 3304, 4,
  3305, 6, 3306, 8, 3307, 10, 3308, 12,
  3309, 14, 3310, 16, 3311, 18, 3430, 0,
  3431, 2, 3432, 4, 3433, 6, 3434, 8,
  3435, 10, 3436, 12, 3437, 14, 3438, 16,
  3439, 18, 3664, 0, 3665, 2, 3666, 4,
  3667, 6, 3668, 8, 3669, 10, 3670, 12,
  3671, 14, 3672, 16, 3673, 18, 3792, 0,
  3793, 2, 3794, 4, 3795, 6, 3796, 8,
  3797, 10, 3798, 12, 3799, 14, 3800, 16,
  3801, 18, 3872, 0, 3873, 2, 3874, 4,
  3875, 6, 3876, 8, 3877, 10, 3878, 12,
  3879, 14, 3880, 16, 3881, 18, 3882, 22,
  3883, 34, 3884, 36, 3885, 38, 3886, 40,
  3887, 42, 3888, 44, 3889, 46, 3890, 48,
  3891, 50, 4160, 0, 4161, 2, 4162, 4,
  4163, 6, 4164, 8, 4165, 10, 4166, 12,
  4167, 14, 4168, 16, 4169, 18, 4969, 2,
  4970, 4, 4971, 6, 4972, 8, 4973, 10,
  4974, 12, 4975, 14, 4976, 16, 4977, 18,
  4978, 28, 4979, 52, 4980, 54, 4981, 56,
  4982, 58, 4983, 60, 4984, 62, 4985, 64,
  4986, 66, 4987, 30, 4988, 68, 5870, 70,
  5871, 72, 5872, 74, 6112, 0, 6113, 2,
  6114, 4, 6115, 6, 6116, 8, 6117, 10,
  6118, 12, 6119, 14, 6120, 16, 6121, 18,
  6160, 0, 6161, 2, 6162, 4, 6163, 6,
  6164, 8, 6165, 10, 6166, 12, 6167, 14,
  6168, 16, 6169, 18, 8304, 0, 8308, 8,
  8309, 10, 8310, 12, 8311, 14, 8312, 16,
  8313, 18, 8320, 0, 8321, 2, 8322, 4,
  8323, 6, 8324, 8, 8325, 10, 8326, 12,
  8327, 14, 8328, 16, 8329, 18, 8531, 76,
  8532, 78, 8533, 80, 8534, 82, 8535, 84,
  8536, 86, 8537, 88, 8538, 90, 8539, 92,
  8540, 94, 8541, 96, 8542, 98, 8543, 2,
  8544, 2, 8545, 4, 8546, 6, 8547, 8,
  8548, 10, 8549, 12, 8550, 14, 8551, 16,
  8552, 18, 8553, 28, 8554, 100, 8555, 102,
  8556, 58, 8557, 30, 8558, 104, 8559, 32,
  8560, 2, 8561, 4, 8562, 6, 8563, 8,
  8564, 10, 8565, 12, 8566, 14, 8567, 16,
  8568, 18, 8569, 28, 8570, 100, 8571, 102,
  8572, 58, 8573, 30, 8574, 104, 8575, 32,
  8576, 32, 8577, 106, 8578, 68, 9312, 2,
  9313, 4, 9314, 6, 9315, 8, 9316, 10,
  9317, 12, 9318, 14, 9319, 16, 9320, 18,
  9321, 28, 9322, 100, 9323, 102, 9324, 108,
  9325, 110, 9326, 112, 9327, 26, 9328, 70,
  9329, 72, 9330, 74, 9331, 52, 9332, 2,
  9333, 4, 9334, 6, 9335, 8, 9336, 10,
  9337, 12, 9338, 14, 9339, 16, 9340, 18,
  9341, 28, 9342, 100, 9343, 102, 9344, 108,
  9345, 110, 9346, 112, 9347, 26, 9348, 70,
  9349, 72, 9350, 74, 9351, 52, 9352, 2,
  9353, 4, 9354, 6, 9355, 8, 9356, 10,
  9357, 12, 9358, 14, 9359, 16, 9360, 18,
  9361, 28, 9362, 100, 9363, 102, 9364, 108,
  9365, 110, 9366, 112, 9367, 26, 9368, 70,
  9369, 72, 9370, 74, 9371, 52, 9450, 0,
  9451, 100, 9452, 102, 9453, 108, 9454, 110,
  9455, 112, 9456, 26, 9457, 70, 9458, 72,
  9459, 74, 9460, 52, 9461, 2, 9462, 4,
  9463, 6, 9464, 8, 9465, 10, 9466, 12,
  9467, 14, 9468, 16, 9469, 18, 9470, 28,
  10102, 2, 10103, 4, 10104, 6, 10105, 8,
  10106, 10, 10107, 12, 10108, 14, 10109, 16,
  10110, 18, 10111, 28, 10112, 2, 10113, 4,
  10114, 6, 10115, 8, 10116, 10, 10117, 12,
  10118, 14, 10119, 16, 10120, 18, 10121, 28,
  10122, 2, 10123, 4, 10124, 6, 10125, 8,
  10126, 10, 10127, 12, 10128, 14, 10129, 16,
  10130, 18, 10131, 28, 12295, 0, 12321, 2,
  12322, 4, 12323, 6, 12324, 8, 12325, 10,
  12326, 12, 12327, 14, 12328, 16, 12329, 18,
  12344, 28, 12345, 52, 12346, 54, 12690, 2,
  12691, 4, 12692, 6, 12693, 8, 12832, 2,
  12833, 4, 12834, 6, 12835, 8, 12836, 10,
  12837, 12, 12838, 14, 12839, 16, 12840, 18,
  12841, 28, 12881, 114, 12882, 116, 12883, 118,
  12884, 120, 12885, 122, 12886, 124, 12887, 126,
  12888, 128, 12889, 130, 12890, 54, 12891, 132,
  12892, 134, 12893, 136, 12894, 138, 12895, 140,
  12928, 2, 12929, 4, 12930, 6, 12931, 8,
  12932, 10, 12933, 12, 12934, 14, 12935, 16,
  12936, 18, 12937, 28, 12977, 142, 12978, 144,
  12979, 146, 12980, 148, 12981, 56, 12982, 150,
  12983, 152, 12984, 154, 12985, 156, 12986, 158,
  12987, 160, 12988, 162, 12989, 164, 12990, 166,
  12991, 58, 65296, 0, 65297, 2, 65298, 4,
  65299, 6, 65300, 8, 65301, 10, 65302, 12,
  65303, 14, 65304, 16, 65305, 18, 66336, 2,
  66337, 10, 66338, 28, 66339, 58, 120782, 0,
  120783, 2, 120784, 4, 120785, 6, 120786, 8,
  120787, 10, 120788, 12, 120789, 14, 120790, 16,
  120791, 18, 120792, 0, 120793, 2, 120794, 4,
  120795, 6, 120796, 8, 120797, 10, 120798, 12,
  120799, 14, 120800, 16, 120801, 18, 120802, 0,
  120803, 2, 120804, 4, 120805, 6, 120806, 8,
  120807, 10, 120808, 12, 120809, 14, 120810, 16,
  120811, 18, 120812, 0, 120813, 2, 120814, 4,
  120815, 6, 120816, 8, 120817, 10, 120818, 12,
  120819, 14, 120820, 16, 120821, 18, 120822, 0,
  120823, 2, 120824, 4, 120825, 6, 120826, 8,
  120827, 10, 120828, 12, 120829, 14, 120830, 16,
  120831, 18
};

c_global static const short _ucnum_vals[168] = {
  0, 1, 1, 1, 2, 1, 3, 1,
  4, 1, 5, 1, 6, 1, 7, 1,
  8, 1, 9, 1, 1, 4, 1, 2,
  3, 4, 16, 1, 10, 1, 100, 1,
  1000, 1, 3, 2, 5, 2, 7, 2,
  9, 2, 11, 2, 13, 2, 15, 2,
  17, 2, -1, 2, 20, 1, 30, 1,
  40, 1, 50, 1, 60, 1, 70, 1,
  80, 1, 90, 1, 10000, 1, 17, 1,
  18, 1, 19, 1, 1, 3, 2, 3,
  1, 5, 2, 5, 3, 5, 4, 5,
  1, 6, 5, 6, 1, 8, 3, 8,
  5, 8, 7, 8, 11, 1, 12, 1,
  500, 1, 5000, 1, 13, 1, 14, 1,
  15, 1, 21, 1, 22, 1, 23, 1,
  24, 1, 25, 1, 26, 1, 27, 1,
  28, 1, 29, 1, 31, 1, 32, 1,
  33, 1, 34, 1, 35, 1, 36, 1,
  37, 1, 38, 1, 39, 1, 41, 1,
  42, 1, 43, 1, 44, 1, 45, 1,
  46, 1, 47, 1, 48, 1, 49, 1
};

c_typedef struct {
  krb5_ui_2 bom;
  krb5_ui_2 cnt;
  union {
    krb5_ui_4 bytes;
    krb5_ui_2 len[2];
  } size;
} _ucheader_t;

c_global static krb5_ui_4 masks32[32] = {
  1UL, 2UL, 4UL, 8UL, 16UL, 32UL, 64UL, 128UL,
  256UL, 512UL, 1024UL, 2048UL, 4096UL, 8192UL, 16384UL, 32768UL,
  65536UL, 131072UL, 262144UL, 524288UL, 1048576UL, 2097152UL, 4194304UL, 8388608UL,
  16777216UL, 33554432UL, 67108864UL, 134217728UL, 268435456UL, 536870912UL, 1073741824UL, 2147483648UL
};

c_fn static int _ucprop_lookup(krb5_ui_4 code, krb5_ui_4 n) {
  long l;
  long r;
  long m;
  if (_ucprop_size == 0)
    return 0;
  if ((l = _ucprop_offsets[n]) == 65535)
    return 0;
  for (m = 1; n + m < _ucprop_size && _ucprop_offsets[n + m] == 65535; m++)
    ;
  r = _ucprop_offsets[n + m] - 1;
  while (l <= r) {
    m = (l + r) >> 1;
    m -= (m & 1);
    if (code > _ucprop_ranges[m + 1])
      l = m + 2;
    else
      if (code < _ucprop_ranges[m])
        r = m - 2;
      else
        if (code >= _ucprop_ranges[m] && code <= _ucprop_ranges[m + 1])
          return 1;
  }
  return 0;
}

c_fn int ucisprop(krb5_ui_4 code, krb5_ui_4 mask1, krb5_ui_4 mask2) {
  krb5_ui_4 i;
  if (mask1 == 0 && mask2 == 0)
    return 0;
  for (i = 0; mask1 && i < 32; i++) {
    if ((mask1 & masks32[i]) && _ucprop_lookup(code, i))
      return 1;
  }
  for (i = 32; mask2 && i < _ucprop_size; i++) {
    if ((mask2 & masks32[i & 31]) && _ucprop_lookup(code, i))
      return 1;
  }
  return 0;
}

c_fn static krb5_ui_4 _uccase_lookup(krb5_ui_4 code, long l, long r, int field) {
  long m;
  const krb5_ui_4 * tmp;
  while (l <= r) {
    m = (l + r) >> 1;
    tmp = &_uccase_map[m * 3];
    if (code > *tmp)
      l = m + 1;
    else
      if (code < *tmp)
        r = m - 1;
      else
        if (code == *tmp)
          return tmp[field];
  }
  return code;
}

c_fn krb5_ui_4 uctoupper(krb5_ui_4 code) {
  int field;
  long l;
  long r;
  if (ucisprop(code, 16384, 0))
    return code;
  if (ucisprop(code, 32768, 0)) {
    field = 2;
    l = _uccase_len[0];
    r = (l + _uccase_len[1]) - 1;
  } else {
    field = 1;
    l = _uccase_len[0] + _uccase_len[1];
    r = _uccase_size - 1;
  }
  return _uccase_lookup(code, l, r, field);
}

c_fn krb5_ui_4 uctolower(krb5_ui_4 code) {
  int field;
  long l;
  long r;
  if (ucisprop(code, 32768, 0))
    return code;
  if (ucisprop(code, 16384, 0)) {
    field = 1;
    l = 0;
    r = _uccase_len[0] - 1;
  } else {
    field = 2;
    l = _uccase_len[0] + _uccase_len[1];
    r = _uccase_size - 1;
  }
  return _uccase_lookup(code, l, r, field);
}

c_fn krb5_ui_4 uctotitle(krb5_ui_4 code) {
  int field;
  long l;
  long r;
  if (ucisprop(code, 65536, 0))
    return code;
  field = 2;
  if (ucisprop(code, 16384, 0)) {
    l = 0;
    r = _uccase_len[0] - 1;
  } else {
    l = _uccase_len[0];
    r = (l + _uccase_len[1]) - 1;
  }
  return _uccase_lookup(code, l, r, field);
}

c_fn int uccomp(krb5_ui_4 node1, krb5_ui_4 node2, krb5_ui_4 * comp) {
  int l;
  int r;
  int m;
  l = 0;
  r = _uccomp_size - 1;
  while (l <= r) {
    m = ((r + l) >> 1);
    m -= m & 3;
    if (node1 > _uccomp_data[m + 2])
      l = m + 4;
    else
      if (node1 < _uccomp_data[m + 2])
        r = m - 4;
      else
        if (node2 > _uccomp_data[m + 3])
          l = m + 4;
        else
          if (node2 < _uccomp_data[m + 3])
            r = m - 4;
          else {
            *comp = _uccomp_data[m];
            return 1;
          }
  }
  return 0;
}

c_fn int uccomp_hangul(krb5_ui_4 * str, int len) {
  const int SBase = 44032;
  const int LBase = 4352;
  const int VBase = 4449;
  const int TBase = 4519;
  const int LCount = 19;
  const int VCount = 21;
  const int TCount = 28;
  const int NCount = VCount * TCount;
  const int SCount = LCount * NCount;
  int i;
  int rlen;
  krb5_ui_4 ch;
  krb5_ui_4 last;
  krb5_ui_4 lindex;
  krb5_ui_4 sindex;
  last = str[0];
  rlen = 1;
  for (i = 1; i < len; i++) {
    ch = str[i];
    lindex = last - LBase;
    if (lindex < (krb5_ui_4)LCount) {
      krb5_ui_4 vindex = ch - VBase;
      if (vindex < (krb5_ui_4)VCount) {
        last = SBase + (lindex * VCount + vindex) * TCount;
        str[rlen - 1] = last;
        continue;
      }
    }
    sindex = last - SBase;
    if (sindex < (krb5_ui_4)SCount && (sindex % TCount) == 0) {
      krb5_ui_4 tindex = ch - TBase;
      if (tindex <= (krb5_ui_4)TCount) {
        last += tindex;
        str[rlen - 1] = last;
        continue;
      }
    }
    last = ch;
    str[rlen] = ch;
    rlen++;
  }
  return rlen;
}

c_fn int uccanoncomp(krb5_ui_4 * str, int len) {
  int i;
  int stpos;
  int copos;
  krb5_ui_4 cl;
  krb5_ui_4 prevcl;
  krb5_ui_4 st;
  krb5_ui_4 ch;
  krb5_ui_4 co;
  st = str[0];
  stpos = 0;
  copos = 1;
  prevcl = uccombining_class(st) == 0 ? 0 : 256;
  for (i = 1; i < len; i++) {
    ch = str[i];
    cl = uccombining_class(ch);
    if (uccomp(st, ch, &co) && (prevcl < cl || prevcl == 0))
      st = str[stpos] = co;
    else {
      if (cl == 0) {
        stpos = copos;
        st = ch;
      }
      prevcl = cl;
      str[copos++] = ch;
    }
  }
  return uccomp_hangul(str, copos);
}

c_fn int ucdecomp(krb5_ui_4 code, krb5_ui_4 * num, krb5_ui_4 * * decomp) {
  long l;
  long r;
  long m;
  if (code < _ucdcmp_nodes[0]) {
    return 0;
  }
  l = 0;
  r = _ucdcmp_nodes[_ucdcmp_size] - 1;
  while (l <= r) {
    m = (l + r) >> 1;
    m -= (m & 1);
    if (code > _ucdcmp_nodes[m])
      l = m + 2;
    else
      if (code < _ucdcmp_nodes[m])
        r = m - 2;
      else
        if (code == _ucdcmp_nodes[m]) {
          *num = _ucdcmp_nodes[m + 3] - _ucdcmp_nodes[m + 1];
          *decomp = (krb5_ui_4 *)&_ucdcmp_decomp[_ucdcmp_nodes[m + 1]];
          return 1;
        }
  }
  return 0;
}

c_fn int uckdecomp(krb5_ui_4 code, krb5_ui_4 * num, krb5_ui_4 * * decomp) {
  long l;
  long r;
  long m;
  if (code < _uckdcmp_nodes[0]) {
    return 0;
  }
  l = 0;
  r = _uckdcmp_nodes[_uckdcmp_size] - 1;
  while (l <= r) {
    m = (l + r) >> 1;
    m -= (m & 1);
    if (code > _uckdcmp_nodes[m])
      l = m + 2;
    else
      if (code < _uckdcmp_nodes[m])
        r = m - 2;
      else
        if (code == _uckdcmp_nodes[m]) {
          *num = _uckdcmp_nodes[m + 3] - _uckdcmp_nodes[m + 1];
          *decomp = (krb5_ui_4 *)&_uckdcmp_decomp[_uckdcmp_nodes[m + 1]];
          return 1;
        }
  }
  return 0;
}

c_fn int ucdecomp_hangul(krb5_ui_4 code, krb5_ui_4 * num, krb5_ui_4 * decomp) {
  if (!((code) >= 44032 && (code) <= 55295))
    return 0;
  code -= 44032;
  decomp[0] = 4352 + (krb5_ui_4)(code / 588);
  decomp[1] = 4449 + (krb5_ui_4)((code % 588) / 28);
  decomp[2] = 4519 + (krb5_ui_4)(code % 28);
  *num = (decomp[2] != 4519) ? 3 : 2;
  return 1;
}

c_fn static int uccanoncompatdecomp(const krb5_ui_4 * in, int inlen, krb5_ui_4 * * out, int * outlen, short mode) {
  int l;
  int size;
  unsigned int i;
  unsigned int j;
  unsigned int k;
  krb5_ui_4 num;
  krb5_ui_4 class;
  krb5_ui_4 * decomp;
  krb5_ui_4 hangdecomp[3];
  size = inlen * 2;
  *out = (krb5_ui_4 *)malloc(size * (sizeof((**out))));
  if (*out == ((void *)0))
    return *outlen = -1;
  i = 0;
  for (j = 0; j < (unsigned int)inlen; j++) {
    if (mode ? uckdecomp(in[j], &num, &decomp) : ucdecomp(in[j], &num, &decomp)) {
      if (size - i < num) {
        size = inlen + i - j + num - 1;
        *out = (krb5_ui_4 *)realloc(*out, size * (sizeof((**out))));
        if (*out == ((void *)0))
          return *outlen = -1;
      }
      for (k = 0; k < num; k++) {
        class = uccombining_class(decomp[k]);
        if (class == 0) {
          (*out)[i] = decomp[k];
        } else {
          for (l = i; l > 0; l.-)
            if (class >= uccombining_class((*out)[l - 1]))
              break;
          memmove(*out + l + 1, *out + l, (i - l) * (sizeof((**out))));
          (*out)[l] = decomp[k];
        }
        i++;
      }
    } else
      if (ucdecomp_hangul(in[j], &num, hangdecomp)) {
        if (size - i < num) {
          size = inlen + i - j + num - 1;
          *out = (krb5_ui_4 *)realloc(*out, size * (sizeof((**out))));
          if (*out == ((void *)0))
            return *outlen = -1;
        }
        for (k = 0; k < num; k++) {
          (*out)[i] = hangdecomp[k];
          i++;
        }
      } else {
        if (size - i < 1) {
          size = inlen + i - j;
          *out = (krb5_ui_4 *)realloc(*out, size * (sizeof((**out))));
          if (*out == ((void *)0))
            return *outlen = -1;
        }
        class = uccombining_class(in[j]);
        if (class == 0) {
          (*out)[i] = in[j];
        } else {
          for (l = i; l > 0; l.-)
            if (class >= uccombining_class((*out)[l - 1]))
              break;
          memmove(*out + l + 1, *out + l, (i - l) * (sizeof((**out))));
          (*out)[l] = in[j];
        }
        i++;
      }
  }
  return *outlen = i;
}

c_fn int uccanondecomp(const krb5_ui_4 * in, int inlen, krb5_ui_4 * * out, int * outlen) {
  return uccanoncompatdecomp(in, inlen, out, outlen, 0);
}

c_fn int uccompatdecomp(const krb5_ui_4 * in, int inlen, krb5_ui_4 * * out, int * outlen) {
  return uccanoncompatdecomp(in, inlen, out, outlen, 1);
}

c_fn krb5_ui_4 uccombining_class(krb5_ui_4 code) {
  long l;
  long r;
  long m;
  l = 0;
  r = _uccmcl_size - 1;
  while (l <= r) {
    m = (l + r) >> 1;
    m -= (m % 3);
    if (code > _uccmcl_nodes[m + 1])
      l = m + 3;
    else
      if (code < _uccmcl_nodes[m])
        r = m - 3;
      else
        if (code >= _uccmcl_nodes[m] && code <= _uccmcl_nodes[m + 1])
          return _uccmcl_nodes[m + 2];
  }
  return 0;
}

c_fn int ucnumber_lookup(krb5_ui_4 code, struct ucnumber * num) {
  long l;
  long r;
  long m;
  short * vp;
  l = 0;
  r = _ucnum_size - 1;
  while (l <= r) {
    m = (l + r) >> 1;
    m -= (m & 1);
    if (code > _ucnum_nodes[m])
      l = m + 2;
    else
      if (code < _ucnum_nodes[m])
        r = m - 2;
      else {
        vp = (short *)_ucnum_vals + _ucnum_nodes[m + 1];
        num->numerator = (int)*vp++;
        num->denominator = (int)*vp;
        return 1;
      }
  }
  return 0;
}

c_fn int ucdigit_lookup(krb5_ui_4 code, int * digit) {
  long l;
  long r;
  long m;
  short * vp;
  l = 0;
  r = _ucnum_size - 1;
  while (l <= r) {
    m = (l + r) >> 1;
    m -= (m & 1);
    if (code > _ucnum_nodes[m])
      l = m + 2;
    else
      if (code < _ucnum_nodes[m])
        r = m - 2;
      else {
        vp = (short *)_ucnum_vals + _ucnum_nodes[m + 1];
        if (*vp == *(vp + 1)) {
          *digit = *vp;
          return 1;
        }
        return 0;
      }
  }
  return 0;
}

c_fn struct ucnumber ucgetnumber(krb5_ui_4 code) {
  struct ucnumber num;
  num.numerator = num.denominator = -111;
  (void)ucnumber_lookup(code, &num);
  return num;
}

c_fn int ucgetdigit(krb5_ui_4 code) {
  int dig;
  dig = -111;
  (void)ucdigit_lookup(code, &dig);
  return dig;
}

c_fn int ucdata_load(char * paths, int masks) {
  return 0;
}

c_fn void ucdata_unload(int masks) {
}

c_fn int ucdata_reload(char * paths, int masks) {
  return 0;
}

c_tu_end sourceTU

end Krb5.LibKrb5UnicodeUcdata.Ucdata
