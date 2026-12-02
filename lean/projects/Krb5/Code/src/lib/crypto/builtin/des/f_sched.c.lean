import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibCryptoBuiltinDes.FSched

open C99

c_tu_begin sourceTU "src/lib/crypto/builtin/des/f_sched.c"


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
  ((void)(sizeof((__assert_single_arg(r == 0)))), __c_stmt_expr({ if (r == 0) { } else __assert_fail("r == 0", "../../../../include/k5-thread.h", 376, __PRETTY_FUNCTION__); }));
}

c_fn static inline void k5_mutex_unlock(k5_mutex_t * m) {
  int r = k5_os_mutex_unlock(m);
  if (r != 0) {
    fprintf(stderr, "k5_mutex_unlock: Received error %d (%s)\x0a", r, strerror(r));
  }
  ((void)(sizeof((__assert_single_arg(r == 0)))), __c_stmt_expr({ if (r == 0) { } else __assert_fail("r == 0", "../../../../include/k5-thread.h", 388, __PRETTY_FUNCTION__); }));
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

c_typedef krb5_int32 krb5_enctype;

c_typedef krb5_int32 krb5_cksumtype;

c_typedef krb5_int32 krb5_authdatatype;

c_typedef krb5_int32 krb5_keyusage;

c_typedef krb5_int32 krb5_cryptotype;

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

c_struct _krb5_keyblock {
  krb5_magic magic;
  krb5_enctype enctype;
  unsigned int length;
  krb5_octet * contents;
};

c_typedef struct _krb5_keyblock krb5_keyblock;

c_fwd struct krb5_key_st;

c_typedef struct krb5_key_st * krb5_key;

c_struct _krb5_crypto_iov {
  krb5_cryptotype flags;
  krb5_data data;
};

c_typedef struct _krb5_crypto_iov krb5_crypto_iov;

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

c_struct krb5_enc_provider {
  size_t block_size;
  size_t keybytes;
  size_t keylength;
  krb5_error_code (*encrypt)(krb5_key, const krb5_data *, krb5_crypto_iov *, size_t);
  krb5_error_code (*decrypt)(krb5_key, const krb5_data *, krb5_crypto_iov *, size_t);
  krb5_error_code (*cbc_mac)(krb5_key, const krb5_crypto_iov *, size_t, const krb5_data *, krb5_data *);
  krb5_error_code (*init_state)(const krb5_keyblock *, krb5_keyusage, krb5_data *);
  void (*free_state)(krb5_data *);
  void (*key_cleanup)(krb5_key);
};

c_struct krb5_hash_provider {
  char hash_name[8];
  size_t hashsize;
  size_t blocksize;
  krb5_error_code (*hash)(const krb5_crypto_iov *, size_t, krb5_data *);
};

c_fwd struct krb5_keytypes;

c_typedef unsigned int (*crypto_length_func)(const struct krb5_keytypes *, krb5_cryptotype);

c_typedef krb5_error_code (*crypt_func)(const struct krb5_keytypes *, krb5_key, krb5_keyusage, const krb5_data *, krb5_crypto_iov *, size_t);

c_typedef krb5_error_code (*str2key_func)(const struct krb5_keytypes *, const krb5_data *, const krb5_data *, const krb5_data *, krb5_keyblock *);

c_typedef krb5_error_code (*rand2key_func)(const krb5_data *, krb5_keyblock *);

c_typedef krb5_error_code (*prf_func)(const struct krb5_keytypes *, krb5_key, const krb5_data *, krb5_data *);

c_struct krb5_keytypes {
  krb5_enctype etype;
  char * name;
  char * aliases[2];
  char * out_string;
  const struct krb5_enc_provider * enc;
  const struct krb5_hash_provider * hash;
  size_t prf_length;
  crypto_length_func crypto_length;
  crypt_func encrypt;
  crypt_func decrypt;
  str2key_func str2key;
  rand2key_func rand2key;
  prf_func prf;
  krb5_cksumtype required_ctype;
  krb5_flags flags;
  unsigned int ssf;
};

c_global extern const struct krb5_keytypes krb5int_enctypes_list[];

c_global extern const int krb5int_enctypes_length;

c_fwd struct krb5_cksumtypes;

c_typedef krb5_error_code (*checksum_func)(const struct krb5_cksumtypes *, krb5_key, krb5_keyusage, const krb5_crypto_iov *, size_t, krb5_data *);

c_typedef krb5_error_code (*verify_func)(const struct krb5_cksumtypes *, krb5_key, krb5_keyusage, const krb5_crypto_iov *, size_t, const krb5_data *, krb5_boolean *);

c_struct krb5_cksumtypes {
  krb5_cksumtype ctype;
  char * name;
  char * aliases[2];
  char * out_string;
  const struct krb5_enc_provider * enc;
  const struct krb5_hash_provider * hash;
  checksum_func checksum;
  verify_func verify;
  unsigned int compute_size;
  unsigned int output_size;
  krb5_flags flags;
};

c_global extern const struct krb5_cksumtypes krb5int_cksumtypes_list[];

c_global extern const size_t krb5int_cksumtypes_length;

c_struct iov_cursor {
  const krb5_crypto_iov * iov;
  size_t iov_count;
  size_t block_size;
  krb5_boolean signing;
  size_t in_iov;
  size_t in_pos;
  size_t out_iov;
  size_t out_pos;
};

c_fn static inline const struct krb5_keytypes * find_enctype(krb5_enctype enctype) {
  int i;
  for (i = 0; i < krb5int_enctypes_length; i++) {
    if (krb5int_enctypes_list[i].etype == enctype)
      break;
  }
  if (i == krb5int_enctypes_length)
    return ((void *)0);
  return &krb5int_enctypes_list[i];
}

c_fn static inline const struct krb5_cksumtypes * find_cksumtype(krb5_cksumtype ctype) {
  size_t i;
  for (i = 0; i < krb5int_cksumtypes_length; i++) {
    if (krb5int_cksumtypes_list[i].ctype == ctype)
      break;
  }
  if (i == krb5int_cksumtypes_length)
    return ((void *)0);
  return &krb5int_cksumtypes_list[i];
}

c_fn static inline krb5_error_code verify_key(const struct krb5_cksumtypes * ctp, krb5_key key) {
  const struct krb5_keytypes * ktp;
  ktp = key ? find_enctype(key->keyblock.enctype) : ((void *)0);
  if (ctp->enc != ((void *)0) && (!ktp || ktp->enc != ctp->enc))
    return (-1765328196L);
  if (key && (!ktp || key->keyblock.length != ktp->enc->keylength))
    return (-1765328195L);
  return 0;
}

c_fn static inline krb5_error_code encrypt_block(const struct krb5_enc_provider * enc, krb5_key key, krb5_data * block) {
  krb5_crypto_iov iov;
  if (block->length != enc->block_size || enc->block_size == 1)
    return 22;
  iov.flags = 2;
  iov.data = *block;
  if (enc->cbc_mac != ((void *)0))
    return enc->cbc_mac(key, &iov, 1, ((void *)0), block);
  else
    return enc->encrypt(key, 0, &iov, 1);
}

c_fn static inline size_t iov_total_length(const krb5_crypto_iov * data, size_t num_data, krb5_boolean signing) {
  size_t i;
  size_t total = 0;
  for (i = 0; i < num_data; i++) {
    if (signing ? ((((&data[i])->flags == 1) || ((&data[i])->flags == 2 || (&data[i])->flags == 4)) || (&data[i])->flags == 3) : (((&data[i])->flags == 1) || ((&data[i])->flags == 2 || (&data[i])->flags == 4)))
      total += data[i].data.length;
  }
  return total;
}

c_fn static inline size_t iov_cursor_contig_blocks(struct iov_cursor * c) {
  return (c->iov[c->in_iov].data.length - c->in_pos) / c->block_size;
}

c_fn static inline unsigned char * iov_cursor_ptr(struct iov_cursor * c) {
  return (unsigned char *)&c->iov[c->in_iov].data.data[c->in_pos];
}

c_fn static inline void iov_cursor_advance(struct iov_cursor * c, size_t nblocks) {
  c->in_pos += nblocks * c->block_size;
  c->out_pos += nblocks * c->block_size;
}

c_struct des_ks_struct {
  int _[2];
};

c_proto int mit_des_make_key_sched(unsigned char * arg0, struct des_ks_struct * arg1);

c_global static const unsigned int PC1_CL[8] = { 0, 16, 4096, 4112, 1048576, 1048592, 1052672, 1052688 };

c_global static const unsigned int PC1_DL[16] = {
  0, 1048576, 4096, 1052672, 16, 1048592, 4112, 1052688,
  1, 1048577, 4097, 1052673, 17, 1048593, 4113, 1052689
};

c_global static const unsigned int PC1_CR[16] = {
  0, 1, 256, 257, 65536, 65537, 65792, 65793,
  16777216, 16777217, 16777472, 16777473, 16842752, 16842753, 16843008, 16843009
};

c_global static const unsigned int PC1_DR[8] = { 0, 16777216, 65536, 16842752, 256, 16777472, 65792, 16843008 };

c_global static const unsigned int PC2_C[4][64] = { {
    0, 4, 65536, 65540, 1024, 1028, 66560, 66564,
    32, 36, 65568, 65572, 1056, 1060, 66592, 66596,
    16777216, 16777220, 16842752, 16842756, 16778240, 16778244, 16843776, 16843780,
    16777248, 16777252, 16842784, 16842788, 16778272, 16778276, 16843808, 16843812,
    131072, 131076, 196608, 196612, 132096, 132100, 197632, 197636,
    131104, 131108, 196640, 196644, 132128, 132132, 197664, 197668,
    16908288, 16908292, 16973824, 16973828, 16909312, 16909316, 16974848, 16974852,
    16908320, 16908324, 16973856, 16973860, 16909344, 16909348, 16974880, 16974884
  }, {
    0, 33554432, 2048, 33556480, 524288, 34078720, 526336, 34080768,
    1, 33554433, 2049, 33556481, 524289, 34078721, 526337, 34080769,
    256, 33554688, 2304, 33556736, 524544, 34078976, 526592, 34081024,
    257, 33554689, 2305, 33556737, 524545, 34078977, 526593, 34081025,
    268435456, 301989888, 268437504, 301991936, 268959744, 302514176, 268961792, 302516224,
    268435457, 301989889, 268437505, 301991937, 268959745, 302514177, 268961793, 302516225,
    268435712, 301990144, 268437760, 301992192, 268960000, 302514432, 268962048, 302516480,
    268435713, 301990145, 268437761, 301992193, 268960001, 302514433, 268962049, 302516481
  }, {
    0, 262144, 8192, 270336, 1048576, 1310720, 1056768, 1318912,
    536870912, 537133056, 536879104, 537141248, 537919488, 538181632, 537927680, 538189824,
    8, 262152, 8200, 270344, 1048584, 1310728, 1056776, 1318920,
    536870920, 537133064, 536879112, 537141256, 537919496, 538181640, 537927688, 538189832,
    2097152, 2359296, 2105344, 2367488, 3145728, 3407872, 3153920, 3416064,
    538968064, 539230208, 538976256, 539238400, 540016640, 540278784, 540024832, 540286976,
    2097160, 2359304, 2105352, 2367496, 3145736, 3407880, 3153928, 3416072,
    538968072, 539230216, 538976264, 539238408, 540016648, 540278792, 540024840, 540286984
  }, {
    0, 16, 134217728, 134217744, 512, 528, 134218240, 134218256,
    2, 18, 134217730, 134217746, 514, 530, 134218242, 134218258,
    67108864, 67108880, 201326592, 201326608, 67109376, 67109392, 201327104, 201327120,
    67108866, 67108882, 201326594, 201326610, 67109378, 67109394, 201327106, 201327122,
    4096, 4112, 134221824, 134221840, 4608, 4624, 134222336, 134222352,
    4098, 4114, 134221826, 134221842, 4610, 4626, 134222338, 134222354,
    67112960, 67112976, 201330688, 201330704, 67113472, 67113488, 201331200, 201331216,
    67112962, 67112978, 201330690, 201330706, 67113474, 67113490, 201331202, 201331218
  } };

c_global static const unsigned int PC2_D[4][64] = { {
    0, 33554432, 131072, 33685504, 256, 33554688, 131328, 33685760,
    8, 33554440, 131080, 33685512, 264, 33554696, 131336, 33685768,
    2097152, 35651584, 2228224, 35782656, 2097408, 35651840, 2228480, 35782912,
    2097160, 35651592, 2228232, 35782664, 2097416, 35651848, 2228488, 35782920,
    512, 33554944, 131584, 33686016, 768, 33555200, 131840, 33686272,
    520, 33554952, 131592, 33686024, 776, 33555208, 131848, 33686280,
    2097664, 35652096, 2228736, 35783168, 2097920, 35652352, 2228992, 35783424,
    2097672, 35652104, 2228744, 35783176, 2097928, 35652360, 2229000, 35783432
  }, {
    0, 4096, 32, 4128, 1048576, 1052672, 1048608, 1052704,
    134217728, 134221824, 134217760, 134221856, 135266304, 135270400, 135266336, 135270432,
    4, 4100, 36, 4132, 1048580, 1052676, 1048612, 1052708,
    134217732, 134221828, 134217764, 134221860, 135266308, 135270404, 135266340, 135270436,
    1024, 5120, 1056, 5152, 1049600, 1053696, 1049632, 1053728,
    134218752, 134222848, 134218784, 134222880, 135267328, 135271424, 135267360, 135271456,
    1028, 5124, 1060, 5156, 1049604, 1053700, 1049636, 1053732,
    134218756, 134222852, 134218788, 134222884, 135267332, 135271428, 135267364, 135271460
  }, {
    0, 268435456, 65536, 268500992, 2, 268435458, 65538, 268500994,
    8192, 268443648, 73728, 268509184, 8194, 268443650, 73730, 268509186,
    262144, 268697600, 327680, 268763136, 262146, 268697602, 327682, 268763138,
    270336, 268705792, 335872, 268771328, 270338, 268705794, 335874, 268771330,
    536870912, 805306368, 536936448, 805371904, 536870914, 805306370, 536936450, 805371906,
    536879104, 805314560, 536944640, 805380096, 536879106, 805314562, 536944642, 805380098,
    537133056, 805568512, 537198592, 805634048, 537133058, 805568514, 537198594, 805634050,
    537141248, 805576704, 537206784, 805642240, 537141250, 805576706, 537206786, 805642242
  }, {
    0, 67108864, 1, 67108865, 16777216, 83886080, 16777217, 83886081,
    16, 67108880, 17, 67108881, 16777232, 83886096, 16777233, 83886097,
    524288, 67633152, 524289, 67633153, 17301504, 84410368, 17301505, 84410369,
    524304, 67633168, 524305, 67633169, 17301520, 84410384, 17301521, 84410385,
    2048, 67110912, 2049, 67110913, 16779264, 83888128, 16779265, 83888129,
    2064, 67110928, 2065, 67110929, 16779280, 83888144, 16779281, 83888145,
    526336, 67635200, 526337, 67635201, 17303552, 84412416, 17303553, 84412417,
    526352, 67635216, 526353, 67635217, 17303568, 84412432, 17303569, 84412433
  } };

c_fn int mit_des_make_key_sched(unsigned char * key, struct des_ks_struct * schedule) {
  unsigned int c;
  unsigned int d;
  {
    const unsigned char * k;
    unsigned int tmp;
    k = key;
    tmp = load_32_be(k), k += 4;
    c = PC1_CL[(tmp >> 29) & 7] | (PC1_CL[(tmp >> 21) & 7] << 1) | (PC1_CL[(tmp >> 13) & 7] << 2) | (PC1_CL[(tmp >> 5) & 7] << 3);
    d = PC1_DL[(tmp >> 25) & 15] | (PC1_DL[(tmp >> 17) & 15] << 1) | (PC1_DL[(tmp >> 9) & 15] << 2) | (PC1_DL[(tmp >> 1) & 15] << 3);
    tmp = load_32_be(k), k += 4;
    c |= PC1_CR[(tmp >> 28) & 15] | (PC1_CR[(tmp >> 20) & 15] << 1) | (PC1_CR[(tmp >> 12) & 15] << 2) | (PC1_CR[(tmp >> 4) & 15] << 3);
    d |= PC1_DR[(tmp >> 25) & 7] | (PC1_DR[(tmp >> 17) & 7] << 1) | (PC1_DR[(tmp >> 9) & 7] << 2) | (PC1_DR[(tmp >> 1) & 7] << 3);
  }
  {
    unsigned int ltmp;
    unsigned int rtmp;
    unsigned int * k;
    int two_bit_shifts;
    int i;
    k = (unsigned int *)schedule;
    two_bit_shifts = 32508;
    for (i = 16; i > 0; i.-) {
      if (two_bit_shifts & 1) {
        c = ((c << 2) & 268435452) | (c >> 26);
        d = ((d << 2) & 268435452) | (d >> 26);
      } else {
        c = ((c << 1) & 268435454) | (c >> 27);
        d = ((d << 1) & 268435454) | (d >> 27);
      }
      two_bit_shifts >>= 1;
      ltmp = PC2_C[0][((c >> 22) & 63)] | PC2_C[1][((c >> 15) & 15) | ((c >> 16) & 48)] | PC2_C[2][((c >> 4) & 3) | ((c >> 9) & 60)] | PC2_C[3][((c) & 7) | ((c >> 4) & 56)];
      rtmp = PC2_D[0][((d >> 22) & 63)] | PC2_D[1][((d >> 14) & 15) | ((d >> 15) & 48)] | PC2_D[2][((d >> 7) & 63)] | PC2_D[3][((d) & 3) | ((d >> 1) & 60)];
      *k++ = (ltmp & 16776960) | (rtmp & 4278190335U);
      *k++ = (ltmp & 4278190335U) | (rtmp & 16776960);
    }
  }
  return (0);
}

c_tu_end sourceTU

end Krb5.LibCryptoBuiltinDes.FSched
