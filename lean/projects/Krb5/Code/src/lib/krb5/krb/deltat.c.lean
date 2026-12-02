import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibKrb5Krb.Deltat

open C99

c_tu_begin sourceTU "src/lib/krb5/krb/deltat.c"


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

c_proto krb5_error_code krb5_string_to_deltat(char * string, krb5_deltat * deltatp);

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

c_struct param {
  krb5_int32 delta;
  char * p;
};

c_proto static int mylex(int * intp, struct param * tmv);

c_proto static int yyparse(struct param * arg0);

c_enum yytokentype { tok_NUM = 258, tok_LONGNUM = 259, tok_OVERFLOW = 260, tok_WS = 261 };

c_union YYSTYPE {
  int val;
};

c_typedef union YYSTYPE YYSTYPE;

c_typedef unsigned char yytype_uint8;

c_typedef signed char yytype_int8;

c_typedef unsigned short yytype_uint16;

c_typedef short yytype_int16;

c_union yyalloc {
  yytype_int16 yyss_alloc;
  YYSTYPE yyvs_alloc;
};

c_global static const yytype_uint8 yytranslate[262] = {
  0, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 6, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 7, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 8, 2, 2, 2,
  9, 2, 2, 2, 2, 10, 2, 2,
  2, 2, 2, 11, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2,
  1, 2, 3, 4, 5, 12
};

c_global static const yytype_int8 yypact[42] = {
  -10, -16, 14, 7, -2, -16, -16, -16,
  -16, -16, 21, -16, -16, 13, 25, -10,
  -10, -10, -16, -16, 22, 23, 7, 12,
  -16, -16, -16, 16, -16, 8, -16, 28,
  29, -10, -10, -16, 26, -16, -16, -16,
  32, -16
};

c_global static const yytype_uint8 yydefact[42] = {
  7, 8, 0, 0, 18, 2, 1, 3,
  4, 10, 0, 5, 9, 0, 0, 7,
  7, 7, 14, 6, 0, 17, 23, 0,
  11, 19, 21, 0, 12, 0, 13, 0,
  0, 7, 7, 24, 0, 16, 20, 22,
  0, 15
};

c_global static const yytype_int8 yypgoto[10] = {
  -16, -16, 27, -16, 36, 0, -16, -16,
  -15, -14
};

c_global static const yytype_int8 yydefgoto[10] = {
  -1, 2, 11, 12, 22, 27, 5, 24,
  25, 26
};

c_global static const yytype_uint8 yytable[38] = {
  4, 28, 1, 30, 13, 14, 15, 16,
  17, 18, 7, 8, 9, 10, 6, 23,
  20, 29, 38, 35, 39, 33, 34, 35,
  7, 8, 34, 35, 21, 31, 32, 36,
  37, 40, 29, 41, 3, 19
};

c_global static const yytype_uint8 yycheck[38] = {
  0, 16, 12, 17, 6, 7, 8, 9,
  10, 11, 3, 4, 5, 6, 0, 15,
  3, 17, 33, 11, 34, 9, 10, 11,
  3, 4, 10, 11, 3, 7, 7, 3,
  3, 7, 34, 3, 0, 10
};

c_global static const yytype_uint8 yystos[42] = {
  0, 12, 14, 17, 18, 19, 0, 3,
  4, 5, 6, 15, 16, 6, 7, 8,
  9, 10, 11, 15, 3, 3, 17, 18,
  20, 21, 22, 18, 21, 18, 22, 7,
  7, 9, 10, 11, 3, 3, 21, 22,
  7, 3
};

c_global static const yytype_uint8 yyr1[25] = {
  0, 13, 14, 15, 15, 16, 16, 17,
  17, 18, 18, 19, 19, 19, 19, 19,
  19, 19, 19, 20, 20, 21, 21, 22,
  22
};

c_global static const yytype_uint8 yyr2[25] = {
  0, 2, 1, 1, 1, 1, 2, 0,
  1, 2, 2, 3, 3, 3, 2, 7,
  5, 3, 1, 1, 3, 1, 3, 1,
  2
};

c_fn static void yydestruct(const char * yymsg, int yytype, YYSTYPE * yyvaluep, struct param * tmv) {
  ((void)(yyvaluep));
  ((void)(tmv));
  if (!yymsg)
    yymsg = "Deleting";
  ;
  ((void)(yytype));
}

c_fn static int yyparse(struct param * tmv) {
  int yychar;
  static YYSTYPE yyval_default;
  YYSTYPE yylval = yyval_default;
  int yynerrs;
  int yystate;
  int yyerrstatus;
  yytype_int16 yyssa[200];
  yytype_int16 * yyss;
  yytype_int16 * yyssp;
  YYSTYPE yyvsa[200];
  YYSTYPE * yyvs;
  YYSTYPE * yyvsp;
  unsigned long yystacksize;
  int yyn;
  int yyresult;
  int yytoken = 0;
  YYSTYPE yyval;
  int yylen = 0;
  yyssp = yyss = yyssa;
  yyvsp = yyvs = yyvsa;
  yystacksize = 200;
  ;
  yystate = 0;
  yyerrstatus = 0;
  yynerrs = 0;
  yychar = (-2);
  goto yysetstate;
  yynewstate:
  yyssp++;
  yysetstate:
  *yyssp = yystate;
  if (yyss + yystacksize - 1 <= yyssp) {
    unsigned long yysize = yyssp - yyss + 1;
    if (10000 <= yystacksize)
      goto yyexhaustedlab;
    yystacksize *= 2;
    if (10000 < yystacksize)
      yystacksize = 10000;
    {
      yytype_int16 * yyss1 = yyss;
      union yyalloc * yyptr = (union yyalloc *)malloc(((yystacksize) * ((sizeof(yytype_int16)) + (sizeof(YYSTYPE))) + ((sizeof(union yyalloc)) - 1)));
      if (!yyptr)
        goto yyexhaustedlab;
      do {
        unsigned long yynewbytes;
        __builtin_memcpy(&yyptr->yyss_alloc, yyss, (yysize) * (sizeof((*(yyss)))));
        yyss = &yyptr->yyss_alloc;
        yynewbytes = yystacksize * (sizeof((*yyss))) + ((sizeof(union yyalloc)) - 1);
        yyptr += yynewbytes / (sizeof((*yyptr)));
      } while (0);
      do {
        unsigned long yynewbytes;
        __builtin_memcpy(&yyptr->yyvs_alloc, yyvs, (yysize) * (sizeof((*(yyvs)))));
        yyvs = &yyptr->yyvs_alloc;
        yynewbytes = yystacksize * (sizeof((*yyvs))) + ((sizeof(union yyalloc)) - 1);
        yyptr += yynewbytes / (sizeof((*yyptr)));
      } while (0);
      if (yyss1 != yyssa)
        free(yyss1);
    }
    yyssp = yyss + yysize - 1;
    yyvsp = yyvs + yysize - 1;
    ;
    if (yyss + yystacksize - 1 <= yyssp)
      goto yyabortlab;
  }
  ;
  if (yystate == 6)
    goto yyacceptlab;
  goto yybackup;
  yybackup:
  yyn = yypact[yystate];
  if ((!!((yyn) == (-16))))
    goto yydefault;
  if (yychar == (-2)) {
    ;
    yychar = mylex(&(&yylval)->val, (tmv));
  }
  if (yychar <= 0) {
    yychar = yytoken = 0;
    ;
  } else {
    yytoken = ((unsigned int)(yychar) <= 261 ? yytranslate[yychar] : 2);
    ;
  }
  yyn += yytoken;
  if (yyn < 0 || 37 < yyn || yycheck[yyn] != yytoken)
    goto yydefault;
  yyn = yytable[yyn];
  if (yyn <= 0) {
    if (0)
      goto yyerrlab;
    yyn = -yyn;
    goto yyreduce;
  }
  if (yyerrstatus)
    yyerrstatus.-;
  ;
  yychar = (-2);
  yystate = yyn;
  *++yyvsp = yylval;
  goto yynewstate;
  yydefault:
  yyn = yydefact[yystate];
  if (yyn == 0)
    goto yyerrlab;
  goto yyreduce;
  yyreduce:
  yylen = yyr2[yyn];
  yyval = yyvsp[1 - yylen];
  ;
  switch (yyn) {
  case 6:
    {
      (yyval.val) = -(yyvsp[0].val);
    }
  break;
  case 9:
    {
      (yyval.val) = (yyvsp[0].val);
    }
  break;
  case 10:
    {
      goto yyerrorlab;
    }
  break;
  case 11:
    {
      {
        if (((yyvsp[-2].val)) > (2147483647 / (24 * 3600)) || ((yyvsp[-2].val)) < ((-2147483647 - 1) / (24 * 3600)) || (0) > (2147483647 / 3600) || (0) < ((-2147483647 - 1) / 3600) || (0) > (2147483647 / 60) || (0) < ((-2147483647 - 1) / 60))
          goto yyerrorlab;
        tmv->delta = (yyvsp[-2].val) * (24 * 3600);
        if (!((((tmv->delta)) > 0) ? (((0 * 3600)) <= 2147483647 - ((tmv->delta))) : ((-2147483647 - 1) - ((tmv->delta)) <= ((0 * 3600)))))
          goto yyerrorlab;
        tmv->delta = (tmv->delta) + (0 * 3600);
        if (!((((tmv->delta)) > 0) ? (((0 * 60)) <= 2147483647 - ((tmv->delta))) : ((-2147483647 - 1) - ((tmv->delta)) <= ((0 * 60)))))
          goto yyerrorlab;
        tmv->delta = (tmv->delta) + (0 * 60);
        if (!((((tmv->delta)) > 0) ? ((((yyvsp[0].val))) <= 2147483647 - ((tmv->delta))) : ((-2147483647 - 1) - ((tmv->delta)) <= (((yyvsp[0].val))))))
          goto yyerrorlab;
        tmv->delta = (tmv->delta) + ((yyvsp[0].val));
      }
      ;
    }
  break;
  case 12:
    {
      {
        if ((0) > (2147483647 / (24 * 3600)) || (0) < ((-2147483647 - 1) / (24 * 3600)) || ((yyvsp[-2].val)) > (2147483647 / 3600) || ((yyvsp[-2].val)) < ((-2147483647 - 1) / 3600) || (0) > (2147483647 / 60) || (0) < ((-2147483647 - 1) / 60))
          goto yyerrorlab;
        tmv->delta = 0 * (24 * 3600);
        if (!((((tmv->delta)) > 0) ? ((((yyvsp[-2].val) * 3600)) <= 2147483647 - ((tmv->delta))) : ((-2147483647 - 1) - ((tmv->delta)) <= (((yyvsp[-2].val) * 3600)))))
          goto yyerrorlab;
        tmv->delta = (tmv->delta) + ((yyvsp[-2].val) * 3600);
        if (!((((tmv->delta)) > 0) ? (((0 * 60)) <= 2147483647 - ((tmv->delta))) : ((-2147483647 - 1) - ((tmv->delta)) <= ((0 * 60)))))
          goto yyerrorlab;
        tmv->delta = (tmv->delta) + (0 * 60);
        if (!((((tmv->delta)) > 0) ? ((((yyvsp[0].val))) <= 2147483647 - ((tmv->delta))) : ((-2147483647 - 1) - ((tmv->delta)) <= (((yyvsp[0].val))))))
          goto yyerrorlab;
        tmv->delta = (tmv->delta) + ((yyvsp[0].val));
      }
      ;
    }
  break;
  case 13:
    {
      {
        if ((0) > (2147483647 / (24 * 3600)) || (0) < ((-2147483647 - 1) / (24 * 3600)) || (0) > (2147483647 / 3600) || (0) < ((-2147483647 - 1) / 3600) || ((yyvsp[-2].val)) > (2147483647 / 60) || ((yyvsp[-2].val)) < ((-2147483647 - 1) / 60))
          goto yyerrorlab;
        tmv->delta = 0 * (24 * 3600);
        if (!((((tmv->delta)) > 0) ? (((0 * 3600)) <= 2147483647 - ((tmv->delta))) : ((-2147483647 - 1) - ((tmv->delta)) <= ((0 * 3600)))))
          goto yyerrorlab;
        tmv->delta = (tmv->delta) + (0 * 3600);
        if (!((((tmv->delta)) > 0) ? ((((yyvsp[-2].val) * 60)) <= 2147483647 - ((tmv->delta))) : ((-2147483647 - 1) - ((tmv->delta)) <= (((yyvsp[-2].val) * 60)))))
          goto yyerrorlab;
        tmv->delta = (tmv->delta) + ((yyvsp[-2].val) * 60);
        if (!((((tmv->delta)) > 0) ? ((((yyvsp[0].val))) <= 2147483647 - ((tmv->delta))) : ((-2147483647 - 1) - ((tmv->delta)) <= (((yyvsp[0].val))))))
          goto yyerrorlab;
        tmv->delta = (tmv->delta) + ((yyvsp[0].val));
      }
      ;
    }
  break;
  case 14:
    {
      {
        if ((0) > (2147483647 / (24 * 3600)) || (0) < ((-2147483647 - 1) / (24 * 3600)) || (0) > (2147483647 / 3600) || (0) < ((-2147483647 - 1) / 3600) || (0) > (2147483647 / 60) || (0) < ((-2147483647 - 1) / 60))
          goto yyerrorlab;
        tmv->delta = 0 * (24 * 3600);
        if (!((((tmv->delta)) > 0) ? (((0 * 3600)) <= 2147483647 - ((tmv->delta))) : ((-2147483647 - 1) - ((tmv->delta)) <= ((0 * 3600)))))
          goto yyerrorlab;
        tmv->delta = (tmv->delta) + (0 * 3600);
        if (!((((tmv->delta)) > 0) ? (((0 * 60)) <= 2147483647 - ((tmv->delta))) : ((-2147483647 - 1) - ((tmv->delta)) <= ((0 * 60)))))
          goto yyerrorlab;
        tmv->delta = (tmv->delta) + (0 * 60);
        if (!((((tmv->delta)) > 0) ? ((((yyvsp[-1].val))) <= 2147483647 - ((tmv->delta))) : ((-2147483647 - 1) - ((tmv->delta)) <= (((yyvsp[-1].val))))))
          goto yyerrorlab;
        tmv->delta = (tmv->delta) + ((yyvsp[-1].val));
      }
      ;
    }
  break;
  case 15:
    {
      {
        if (((yyvsp[-6].val)) > (2147483647 / (24 * 3600)) || ((yyvsp[-6].val)) < ((-2147483647 - 1) / (24 * 3600)) || ((yyvsp[-4].val)) > (2147483647 / 3600) || ((yyvsp[-4].val)) < ((-2147483647 - 1) / 3600) || ((yyvsp[-2].val)) > (2147483647 / 60) || ((yyvsp[-2].val)) < ((-2147483647 - 1) / 60))
          goto yyerrorlab;
        tmv->delta = (yyvsp[-6].val) * (24 * 3600);
        if (!((((tmv->delta)) > 0) ? ((((yyvsp[-4].val) * 3600)) <= 2147483647 - ((tmv->delta))) : ((-2147483647 - 1) - ((tmv->delta)) <= (((yyvsp[-4].val) * 3600)))))
          goto yyerrorlab;
        tmv->delta = (tmv->delta) + ((yyvsp[-4].val) * 3600);
        if (!((((tmv->delta)) > 0) ? ((((yyvsp[-2].val) * 60)) <= 2147483647 - ((tmv->delta))) : ((-2147483647 - 1) - ((tmv->delta)) <= (((yyvsp[-2].val) * 60)))))
          goto yyerrorlab;
        tmv->delta = (tmv->delta) + ((yyvsp[-2].val) * 60);
        if (!((((tmv->delta)) > 0) ? ((((yyvsp[0].val))) <= 2147483647 - ((tmv->delta))) : ((-2147483647 - 1) - ((tmv->delta)) <= (((yyvsp[0].val))))))
          goto yyerrorlab;
        tmv->delta = (tmv->delta) + ((yyvsp[0].val));
      }
      ;
    }
  break;
  case 16:
    {
      {
        if ((0) > (2147483647 / (24 * 3600)) || (0) < ((-2147483647 - 1) / (24 * 3600)) || ((yyvsp[-4].val)) > (2147483647 / 3600) || ((yyvsp[-4].val)) < ((-2147483647 - 1) / 3600) || ((yyvsp[-2].val)) > (2147483647 / 60) || ((yyvsp[-2].val)) < ((-2147483647 - 1) / 60))
          goto yyerrorlab;
        tmv->delta = 0 * (24 * 3600);
        if (!((((tmv->delta)) > 0) ? ((((yyvsp[-4].val) * 3600)) <= 2147483647 - ((tmv->delta))) : ((-2147483647 - 1) - ((tmv->delta)) <= (((yyvsp[-4].val) * 3600)))))
          goto yyerrorlab;
        tmv->delta = (tmv->delta) + ((yyvsp[-4].val) * 3600);
        if (!((((tmv->delta)) > 0) ? ((((yyvsp[-2].val) * 60)) <= 2147483647 - ((tmv->delta))) : ((-2147483647 - 1) - ((tmv->delta)) <= (((yyvsp[-2].val) * 60)))))
          goto yyerrorlab;
        tmv->delta = (tmv->delta) + ((yyvsp[-2].val) * 60);
        if (!((((tmv->delta)) > 0) ? ((((yyvsp[0].val))) <= 2147483647 - ((tmv->delta))) : ((-2147483647 - 1) - ((tmv->delta)) <= (((yyvsp[0].val))))))
          goto yyerrorlab;
        tmv->delta = (tmv->delta) + ((yyvsp[0].val));
      }
      ;
    }
  break;
  case 17:
    {
      {
        if ((0) > (2147483647 / (24 * 3600)) || (0) < ((-2147483647 - 1) / (24 * 3600)) || ((yyvsp[-2].val)) > (2147483647 / 3600) || ((yyvsp[-2].val)) < ((-2147483647 - 1) / 3600) || ((yyvsp[0].val)) > (2147483647 / 60) || ((yyvsp[0].val)) < ((-2147483647 - 1) / 60))
          goto yyerrorlab;
        tmv->delta = 0 * (24 * 3600);
        if (!((((tmv->delta)) > 0) ? ((((yyvsp[-2].val) * 3600)) <= 2147483647 - ((tmv->delta))) : ((-2147483647 - 1) - ((tmv->delta)) <= (((yyvsp[-2].val) * 3600)))))
          goto yyerrorlab;
        tmv->delta = (tmv->delta) + ((yyvsp[-2].val) * 3600);
        if (!((((tmv->delta)) > 0) ? ((((yyvsp[0].val) * 60)) <= 2147483647 - ((tmv->delta))) : ((-2147483647 - 1) - ((tmv->delta)) <= (((yyvsp[0].val) * 60)))))
          goto yyerrorlab;
        tmv->delta = (tmv->delta) + ((yyvsp[0].val) * 60);
        if (!((((tmv->delta)) > 0) ? (((0)) <= 2147483647 - ((tmv->delta))) : ((-2147483647 - 1) - ((tmv->delta)) <= ((0)))))
          goto yyerrorlab;
        tmv->delta = (tmv->delta) + (0);
      }
      ;
    }
  break;
  case 18:
    {
      {
        if ((0) > (2147483647 / (24 * 3600)) || (0) < ((-2147483647 - 1) / (24 * 3600)) || (0) > (2147483647 / 3600) || (0) < ((-2147483647 - 1) / 3600) || (0) > (2147483647 / 60) || (0) < ((-2147483647 - 1) / 60))
          goto yyerrorlab;
        tmv->delta = 0 * (24 * 3600);
        if (!((((tmv->delta)) > 0) ? (((0 * 3600)) <= 2147483647 - ((tmv->delta))) : ((-2147483647 - 1) - ((tmv->delta)) <= ((0 * 3600)))))
          goto yyerrorlab;
        tmv->delta = (tmv->delta) + (0 * 3600);
        if (!((((tmv->delta)) > 0) ? (((0 * 60)) <= 2147483647 - ((tmv->delta))) : ((-2147483647 - 1) - ((tmv->delta)) <= ((0 * 60)))))
          goto yyerrorlab;
        tmv->delta = (tmv->delta) + (0 * 60);
        if (!((((tmv->delta)) > 0) ? ((((yyvsp[0].val))) <= 2147483647 - ((tmv->delta))) : ((-2147483647 - 1) - ((tmv->delta)) <= (((yyvsp[0].val))))))
          goto yyerrorlab;
        tmv->delta = (tmv->delta) + ((yyvsp[0].val));
      }
      ;
    }
  break;
  case 20:
    {
      if (((yyvsp[-2].val)) > (2147483647 / 3600) || ((yyvsp[-2].val)) < ((-2147483647 - 1) / 3600))
        goto yyerrorlab;
      if (!(((((yyvsp[-2].val) * 3600)) > 0) ? ((((yyvsp[0].val))) <= 2147483647 - (((yyvsp[-2].val) * 3600))) : ((-2147483647 - 1) - (((yyvsp[-2].val) * 3600)) <= (((yyvsp[0].val))))))
        goto yyerrorlab;
      (yyval.val) = ((yyvsp[-2].val) * 3600) + ((yyvsp[0].val));
    }
  break;
  case 22:
    {
      if (((yyvsp[-2].val)) > (2147483647 / 60) || ((yyvsp[-2].val)) < ((-2147483647 - 1) / 60))
        goto yyerrorlab;
      if (!(((((yyvsp[-2].val) * 60)) > 0) ? ((((yyvsp[0].val))) <= 2147483647 - (((yyvsp[-2].val) * 60))) : ((-2147483647 - 1) - (((yyvsp[-2].val) * 60)) <= (((yyvsp[0].val))))))
        goto yyerrorlab;
      (yyval.val) = ((yyvsp[-2].val) * 60) + ((yyvsp[0].val));
    }
  break;
  case 23:
    {
      (yyval.val) = 0;
    }
  break;
  default:
    break;
  }
  ;
  (yyvsp -= (yylen), yyssp -= (yylen));
  yylen = 0;
  ;
  *++yyvsp = yyval;
  yyn = yyr1[yyn];
  yystate = yypgoto[yyn - 13] + *yyssp;
  if (0 <= yystate && yystate <= 37 && yycheck[yystate] == *yyssp)
    yystate = yytable[yystate];
  else
    yystate = yydefgoto[yyn - 13];
  goto yynewstate;
  yyerrlab:
  yytoken = yychar == (-2) ? (-2) : ((unsigned int)(yychar) <= 261 ? yytranslate[yychar] : 2);
  if (!yyerrstatus) {
    ++yynerrs;
    ;
  }
  if (yyerrstatus == 3) {
    if (yychar <= 0) {
      if (yychar == 0)
        goto yyabortlab;
    } else {
      yydestruct("Error: discarding", yytoken, &yylval, tmv);
      yychar = (-2);
    }
  }
  goto yyerrlab1;
  yyerrorlab:
  if (0)
    goto yyerrorlab;
  (yyvsp -= (yylen), yyssp -= (yylen));
  yylen = 0;
  ;
  yystate = *yyssp;
  goto yyerrlab1;
  yyerrlab1:
  yyerrstatus = 3;
  for (; ; ) {
    yyn = yypact[yystate];
    if (!(!!((yyn) == (-16)))) {
      yyn += 1;
      if (0 <= yyn && yyn <= 37 && yycheck[yyn] == 1) {
        yyn = yytable[yyn];
        if (0 < yyn)
          break;
      }
    }
    if (yyssp == yyss)
      goto yyabortlab;
    yydestruct("Error: popping", yystos[yystate], yyvsp, tmv);
    (yyvsp -= (1), yyssp -= (1));
    yystate = *yyssp;
    ;
  }
  *++yyvsp = yylval;
  ;
  yystate = yyn;
  goto yynewstate;
  yyacceptlab:
  yyresult = 0;
  goto yyreturn;
  yyabortlab:
  yyresult = 1;
  goto yyreturn;
  yyexhaustedlab:
  ;
  yyresult = 2;
  yyreturn:
  if (yychar != (-2)) {
    yytoken = ((unsigned int)(yychar) <= 261 ? yytranslate[yychar] : 2);
    yydestruct("Cleanup: discarding lookahead", yytoken, &yylval, tmv);
  }
  (yyvsp -= (yylen), yyssp -= (yylen));
  ;
  while (yyssp != yyss) {
    yydestruct("Cleanup: popping", yystos[*yyssp], yyvsp, tmv);
    (yyvsp -= (1), yyssp -= (1));
  }
  if (yyss != yyssa)
    free(yyss);
  return yyresult;
}

c_fn static int mylex(int * intp, struct param * tmv) {
  int num;
  int c;
  char * orig_p = (tmv->p);
  if (!(((*(tmv->p)) & ~127) == 0))
    return 0;
  switch (c = *(tmv->p)++) {
  case '-':
  case ':':
  case 'd':
  case 'h':
  case 'm':
  case 's':
    return c;
  case '0':
  case '1':
  case '2':
  case '3':
  case '4':
  case '5':
  case '6':
  case '7':
  case '8':
  case '9':
    num = c - '0';
  while (((*__ctype_b_loc())[(int)(((int)*(tmv->p)))] & (unsigned short)_ISdigit)) {
    if (num > 2147483647 / 10)
      return tok_OVERFLOW;
    num *= 10;
    if (num > 2147483647 - (*(tmv->p) - '0'))
      return tok_OVERFLOW;
    num += *(tmv->p)++ - '0';
  }
  *intp = num;
  return ((tmv->p) - orig_p > 2) ? tok_LONGNUM : tok_NUM;
  case ' ':
  case '\x09':
  case '\x0a':
    while (((*__ctype_b_loc())[(int)(((int)*(tmv->p)))] & (unsigned short)_ISspace))
      (tmv->p)++;
  return tok_WS;
  default:
    return 0;
  }
}

c_fn krb5_error_code krb5_string_to_deltat(char * string, krb5_deltat * deltatp) {
  struct param p;
  p.delta = 0;
  p.p = string;
  if (yyparse(&p))
    return (-1765328136L);
  *deltatp = p.delta;
  return 0;
}

c_tu_end sourceTU

end Krb5.LibKrb5Krb.Deltat
