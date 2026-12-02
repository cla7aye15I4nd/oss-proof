import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibCryptoBuiltinSha2.Sha512

open C99

c_tu_begin sourceTU "src/lib/crypto/builtin/sha2/sha512.c"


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

c_struct sha512state {
  uint64_t sz[2];
  uint64_t counter[8];
  unsigned char save[128];
};

c_typedef struct sha512state SHA384_CTX;

c_typedef struct sha512state SHA512_CTX;

c_proto void k5_sha384_init(SHA384_CTX * arg0);

c_proto void k5_sha384_update(SHA384_CTX * arg0, const void * arg1, size_t arg2);

c_proto void k5_sha384_final(void * arg0, SHA384_CTX * arg1);

c_proto void k5_sha512_init(SHA512_CTX * arg0);

c_proto void k5_sha512_update(SHA512_CTX * arg0, const void * arg1, size_t arg2);

c_proto void k5_sha512_final(void * arg0, SHA512_CTX * arg1);

c_global static const uint64_t constant_512[80] = {
  4794697086780616226ULL, 8158064640168781261ULL, 13096744586834688815ULL, 16840607885511220156ULL, 4131703408338449720ULL, 6480981068601479193ULL, 10538285296894168987ULL, 12329834152419229976ULL,
  15566598209576043074ULL, 1334009975649890238ULL, 2608012711638119052ULL, 6128411473006802146ULL, 8268148722764581231ULL, 9286055187155687089ULL, 11230858885718282805ULL, 13951009754708518548ULL,
  16472876342353939154ULL, 17275323862435702243ULL, 1135362057144423861ULL, 2597628984639134821ULL, 3308224258029322869ULL, 5365058923640841347ULL, 6679025012923562964ULL, 8573033837759648693ULL,
  10970295158949994411ULL, 12119686244451234320ULL, 12683024718118986047ULL, 13788192230050041572ULL, 14330467153632333762ULL, 15395433587784984357ULL, 489312712824947311ULL, 1452737877330783856ULL,
  2861767655752347644ULL, 3322285676063803686ULL, 5560940570517711597ULL, 5996557281743188959ULL, 7280758554555802590ULL, 8532644243296465576ULL, 9350256976987008742ULL, 10552545826968843579ULL,
  11727347734174303076ULL, 12113106623233404929ULL, 14000437183269869457ULL, 14369950271660146224ULL, 15101387698204529176ULL, 15463397548674623760ULL, 17586052441742319658ULL, 1182934255886127544ULL,
  1847814050463011016ULL, 2177327727835720531ULL, 2830643537854262169ULL, 3796741975233480872ULL, 4115178125766777443ULL, 5681478168544905931ULL, 6601373596472566643ULL, 7507060721942968483ULL,
  8399075790359081724ULL, 8693463985226723168ULL, 9568029438360202098ULL, 10144078919501101548ULL, 10430055236837252648ULL, 11840083180663258601ULL, 13761210420658862357ULL, 14299343276471374635ULL,
  14566680578165727644ULL, 15097957966210449927ULL, 16922976911328602910ULL, 17689382322260857208ULL, 500013540394364858ULL, 748580250866718886ULL, 1242879168328830382ULL, 1977374033974150939ULL,
  2944078676154940804ULL, 3659926193048069267ULL, 4368137639120453308ULL, 4836135668995329356ULL, 5532061633213252278ULL, 6448918945643986474ULL, 6902733635092675308ULL, 7801388544844847127ULL
};

c_fn static inline uint64_t cshift64(uint64_t x, unsigned int n) {
  return ((uint64_t)x << (uint64_t)n) | ((uint64_t)x >> ((uint64_t)64 - (uint64_t)n));
}

c_fn void k5_sha512_init(SHA512_CTX * m) {
  m->sz[0] = 0;
  m->sz[1] = 0;
  m->counter[0] = 7640891576956012808ULL;
  m->counter[1] = 13503953896175478587ULL;
  m->counter[2] = 4354685564936845355ULL;
  m->counter[3] = 11912009170470909681ULL;
  m->counter[4] = 5840696475078001361ULL;
  m->counter[5] = 11170449401992604703ULL;
  m->counter[6] = 2270897969802886507ULL;
  m->counter[7] = 6620516959819538809ULL;
}

c_fn static void calc(SHA512_CTX * m, uint64_t * in) {
  uint64_t AA;
  uint64_t BB;
  uint64_t CC;
  uint64_t DD;
  uint64_t EE;
  uint64_t FF;
  uint64_t GG;
  uint64_t HH;
  uint64_t data[80];
  int i;
  AA = m->counter[0];
  BB = m->counter[1];
  CC = m->counter[2];
  DD = m->counter[3];
  EE = m->counter[4];
  FF = m->counter[5];
  GG = m->counter[6];
  HH = m->counter[7];
  for (i = 0; i < 16; ++i)
    data[i] = in[i];
  for (i = 16; i < 80; ++i)
    data[i] = ((((data[i - 2]) >> (19)) | ((data[i - 2]) << (64 - (19)))) ^ (((data[i - 2]) >> (61)) | ((data[i - 2]) << (64 - (61)))) ^ ((data[i - 2]) >> 6)) + data[i - 7] + ((((data[i - 15]) >> (1)) | ((data[i - 15]) << (64 - (1)))) ^ (((data[i - 15]) >> (8)) | ((data[i - 15]) << (64 - (8)))) ^ ((data[i - 15]) >> 7)) + data[i - 16];
  for (i = 0; i < 80; i++) {
    uint64_t T1;
    uint64_t T2;
    T1 = HH + ((((EE) >> (14)) | ((EE) << (64 - (14)))) ^ (((EE) >> (18)) | ((EE) << (64 - (18)))) ^ (((EE) >> (41)) | ((EE) << (64 - (41))))) + (((EE) & (FF)) ^ ((~(EE)) & (GG))) + constant_512[i] + data[i];
    T2 = ((((AA) >> (28)) | ((AA) << (64 - (28)))) ^ (((AA) >> (34)) | ((AA) << (64 - (34)))) ^ (((AA) >> (39)) | ((AA) << (64 - (39))))) + (((AA) & (BB)) ^ ((AA) & (CC)) ^ ((BB) & (CC)));
    HH = GG;
    GG = FF;
    FF = EE;
    EE = DD + T1;
    DD = CC;
    CC = BB;
    BB = AA;
    AA = T1 + T2;
  }
  m->counter[0] += AA;
  m->counter[1] += BB;
  m->counter[2] += CC;
  m->counter[3] += DD;
  m->counter[4] += EE;
  m->counter[5] += FF;
  m->counter[6] += GG;
  m->counter[7] += HH;
}

c_fn static inline uint64_t swap_uint64_t(uint64_t t) {
  uint64_t temp;
  temp = cshift64(t, 32);
  temp = ((temp & 18374966859414961920ULL) >> 8) | ((temp & 71777214294589695ULL) << 8);
  return ((temp & 18446462603027742720ULL) >> 16) | ((temp & 281470681808895ULL) << 16);
}

c_struct x64 {
  uint64_t a;
  uint64_t b;
};

c_fn void k5_sha512_update(SHA512_CTX * m, const void * v, size_t len) {
  const unsigned char * p = v;
  size_t old_sz = m->sz[0];
  size_t offset;
  m->sz[0] += len * 8;
  if (m->sz[0] < old_sz)
    ++m->sz[1];
  offset = (old_sz / 8) % 128;
  while (len > 0) {
    size_t l = (((len) > (128 - offset)) ? (128 - offset) : (len));
    memcpy(m->save + offset, p, l);
    offset += l;
    p += l;
    len -= l;
    if (offset == 128) {
      int i;
      uint64_t current[16];
      struct x64 * us = (struct x64 *)(void *)m->save;
      for (i = 0; i < 8; i++) {
        current[2 * i + 0] = swap_uint64_t(us[i].a);
        current[2 * i + 1] = swap_uint64_t(us[i].b);
      }
      calc(m, current);
      offset = 0;
    }
  }
}

c_fn void k5_sha512_final(void * res, SHA512_CTX * m) {
  unsigned char zeros[144];
  unsigned int offset = (m->sz[0] / 8) % 128;
  unsigned int dstart = (240 - offset - 1) % 128 + 1;
  *zeros = 128;
  memset(zeros + 1, 0, (sizeof((zeros))) - 1);
  zeros[dstart + 15] = (m->sz[0] >> 0) & 255;
  zeros[dstart + 14] = (m->sz[0] >> 8) & 255;
  zeros[dstart + 13] = (m->sz[0] >> 16) & 255;
  zeros[dstart + 12] = (m->sz[0] >> 24) & 255;
  zeros[dstart + 11] = (m->sz[0] >> 32) & 255;
  zeros[dstart + 10] = (m->sz[0] >> 40) & 255;
  zeros[dstart + 9] = (m->sz[0] >> 48) & 255;
  zeros[dstart + 8] = (m->sz[0] >> 56) & 255;
  zeros[dstart + 7] = (m->sz[1] >> 0) & 255;
  zeros[dstart + 6] = (m->sz[1] >> 8) & 255;
  zeros[dstart + 5] = (m->sz[1] >> 16) & 255;
  zeros[dstart + 4] = (m->sz[1] >> 24) & 255;
  zeros[dstart + 3] = (m->sz[1] >> 32) & 255;
  zeros[dstart + 2] = (m->sz[1] >> 40) & 255;
  zeros[dstart + 1] = (m->sz[1] >> 48) & 255;
  zeros[dstart + 0] = (m->sz[1] >> 56) & 255;
  k5_sha512_update(m, zeros, dstart + 16);
  {
    int i;
    unsigned char * r = (unsigned char *)res;
    for (i = 0; i < 8; ++i) {
      r[8 * i + 7] = m->counter[i] & 255;
      r[8 * i + 6] = (m->counter[i] >> 8) & 255;
      r[8 * i + 5] = (m->counter[i] >> 16) & 255;
      r[8 * i + 4] = (m->counter[i] >> 24) & 255;
      r[8 * i + 3] = (m->counter[i] >> 32) & 255;
      r[8 * i + 2] = (m->counter[i] >> 40) & 255;
      r[8 * i + 1] = (m->counter[i] >> 48) & 255;
      r[8 * i] = (m->counter[i] >> 56) & 255;
    }
  }
}

c_fn void k5_sha384_init(SHA384_CTX * m) {
  m->sz[0] = 0;
  m->sz[1] = 0;
  m->counter[0] = 14680500436340154072ULL;
  m->counter[1] = 7105036623409894663ULL;
  m->counter[2] = 10473403895298186519ULL;
  m->counter[3] = 1526699215303891257ULL;
  m->counter[4] = 7436329637833083697ULL;
  m->counter[5] = 10282925794625328401ULL;
  m->counter[6] = 15784041429090275239ULL;
  m->counter[7] = 5167115440072839076ULL;
}

c_fn void k5_sha384_update(SHA384_CTX * m, const void * v, size_t len) {
  k5_sha512_update(m, v, len);
}

c_fn void k5_sha384_final(void * res, SHA384_CTX * m) {
  unsigned char data[64];
  k5_sha512_final(data, m);
  memcpy(res, data, 48);
}

c_tu_end sourceTU

end Krb5.LibCryptoBuiltinSha2.Sha512
