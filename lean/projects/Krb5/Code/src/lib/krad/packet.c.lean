import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibKrad.Packet

open C99

c_tu_begin sourceTU "src/lib/krad/packet.c"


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

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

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

c_pp "extern time_t time(time_t *) __attribute__((nothrow));"
c_proto extern time_t time(time_t * __timer);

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

c_proto int k5_bcmp(const void * p1, const void * p2, size_t n);

c_fwd struct _profile_t;

c_typedef uint8_t krb5_octet;

c_typedef int16_t krb5_int16;

c_typedef uint16_t krb5_ui_2;

c_typedef int32_t krb5_int32;

c_typedef uint32_t krb5_ui_4;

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

c_fwd struct _krb5_context;

c_typedef struct _krb5_context * krb5_context;

c_struct _krb5_keyblock {
  krb5_magic magic;
  krb5_enctype enctype;
  unsigned int length;
  krb5_octet * contents;
};

c_typedef struct _krb5_keyblock krb5_keyblock;

c_struct _krb5_checksum {
  krb5_magic magic;
  krb5_cksumtype checksum_type;
  unsigned int length;
  krb5_octet * contents;
};

c_typedef struct _krb5_checksum krb5_checksum;

c_struct _krb5_crypto_iov {
  krb5_cryptotype flags;
  krb5_data data;
};

c_typedef struct _krb5_crypto_iov krb5_crypto_iov;

c_proto krb5_error_code krb5_c_random_make_octets(krb5_context context, krb5_data * data);

c_proto krb5_error_code krb5_c_make_checksum(krb5_context context, krb5_cksumtype cksumtype, const krb5_keyblock * key, krb5_keyusage usage, const krb5_data * input, krb5_checksum * cksum);

c_struct _krb5_authdata {
  krb5_magic magic;
  krb5_authdatatype ad_type;
  unsigned int length;
  krb5_octet * contents;
};

c_typedef struct _krb5_authdata krb5_authdata;

c_proto void krb5_free_checksum_contents(krb5_context context, krb5_checksum * val);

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

c_proto krb5_error_code k5_hmac_md5(const krb5_data * key, const krb5_crypto_iov * data, size_t num_data, krb5_data * output);

c_fwd struct krad_attrset_st;

c_typedef struct krad_attrset_st krad_attrset;

c_fwd struct krad_packet_st;

c_typedef struct krad_packet_st krad_packet;

c_typedef unsigned char krad_code;

c_typedef unsigned char krad_attr;

c_typedef const krad_packet * (*krad_packet_iter_cb)(void *, krb5_boolean);

c_proto void krad_attrset_free(krad_attrset * set);

c_proto const krb5_data * krad_attrset_get(const krad_attrset * set, krad_attr type, size_t indx);

c_proto ssize_t krad_packet_bytes_needed(const krb5_data * buffer);

c_proto void krad_packet_free(krad_packet * pkt);

c_proto krb5_error_code krad_packet_new_request(krb5_context ctx, const char * secret, krad_code code, const krad_attrset * set, krad_packet_iter_cb cb, void * data, krad_packet * * request);

c_proto krb5_error_code krad_packet_new_response(krb5_context ctx, const char * secret, krad_code code, const krad_attrset * set, const krad_packet * request, krad_packet * * response);

c_proto krb5_error_code krad_packet_decode_request(krb5_context ctx, const char * secret, const krb5_data * buffer, krad_packet_iter_cb cb, void * data, const krad_packet * * duppkt, krad_packet * * reqpkt);

c_proto krb5_error_code krad_packet_decode_response(krb5_context ctx, const char * secret, const krb5_data * buffer, krad_packet_iter_cb cb, void * data, const krad_packet * * reqpkt, krad_packet * * rsppkt);

c_proto const krb5_data * krad_packet_encode(const krad_packet * pkt);

c_proto krad_code krad_packet_get_code(const krad_packet * pkt);

c_proto const krb5_data * krad_packet_get_attr(const krad_packet * pkt, krad_attr type, size_t indx);

c_proto krb5_error_code kr_attrset_encode(const krad_attrset * set, const char * secret, const uint8_t * auth, krb5_boolean add_msgauth, unsigned char * outbuf, size_t * outlen);

c_proto krb5_error_code kr_attrset_decode(krb5_context ctx, const krb5_data * in, const char * secret, const unsigned char * auth, krad_attrset * * set);

c_fn static inline krb5_error_code gai_error_code(int err) {
  switch (err) {
  case 0:
    return 0;
  case -1:
  case -6:
  case -7:
  case -8:
  case -9:
    return 22;
  case -3:
    return 11;
  case -10:
    return 12;
  case -5:
  case -2:
    return 99;
  case -12:
    return 75;
  case -11:
    return (*__errno_location());
  default:
    return 22;
  }
}

c_typedef unsigned char uchar;

c_struct krad_packet_st {
  char buffer[4096];
  krad_attrset * attrset;
  krb5_data pkt;
};

c_typedef struct {
  uchar x[32];
} idmap;

c_fn static inline void idmap_init(idmap * map) {
  memset(map, 0, (sizeof((*map))));
}

c_fn static inline void idmap_set(idmap * map, uchar id) {
  map->x[id / 8] |= 1 << (id % 8);
}

c_fn static inline krb5_boolean idmap_isset(const idmap * map, uchar id) {
  return (map->x[id / 8] & (1 << (id % 8))) != 0;
}

c_fn static inline krb5_error_code idmap_find(const idmap * map, uchar * id) {
  krb5_int16 i;
  for (i = *id; i >= 0 && i <= (127 * 2 + 1); (*id % 2 == 0) ? i++ : i.-) {
    if (!idmap_isset(map, i))
      goto success;
  }
  for (i = *id; i >= 0 && i <= (127 * 2 + 1); (*id % 2 == 1) ? i++ : i.-) {
    if (!idmap_isset(map, i))
      goto success;
  }
  return 34;
  success:
  *id = i;
  return 0;
}

c_fn static inline krb5_error_code randomize(krb5_context ctx, void * buffer, unsigned int size) {
  krb5_data rdata = make_data(buffer, size);
  return krb5_c_random_make_octets(ctx, &rdata);
}

c_fn static krb5_error_code id_generate(krb5_context ctx, krad_packet_iter_cb cb, void * data, uchar * id) {
  krb5_error_code retval;
  const krad_packet * tmp;
  idmap used;
  uchar i;
  retval = randomize(ctx, &i, (sizeof((i))));
  if (retval != 0) {
    if (cb != ((void *)0))
      (*cb)(data, 1);
    return retval;
  }
  if (cb != ((void *)0)) {
    idmap_init(&used);
    for (tmp = (*cb)(data, 0); tmp != ((void *)0); tmp = (*cb)(data, 0))
      idmap_set(&used, tmp->pkt.data[1]);
    retval = idmap_find(&used, &i);
    if (retval != 0)
      return retval;
  }
  *id = i;
  return 0;
}

c_fn static krb5_error_code auth_generate_random(krb5_context ctx, uchar * rauth) {
  krb5_ui_4 trunctime;
  time_t currtime;
  currtime = time(((void *)0));
  if (currtime == (time_t)-1)
    return (*__errno_location());
  trunctime = (krb5_ui_4)currtime;
  memcpy(rauth, &trunctime, (sizeof((trunctime))));
  return randomize(ctx, rauth + (sizeof((trunctime))), (20 - 4) - (sizeof((trunctime))));
}

c_fn static krb5_error_code auth_generate_response(krb5_context ctx, const char * secret, const krad_packet * response, const uchar * auth, uchar * rauth) {
  krb5_error_code retval;
  krb5_checksum hash;
  krb5_data data;
  retval = alloc_data(&data, response->pkt.length + strlen(secret));
  if (retval != 0)
    return retval;
  memcpy(data.data, response->pkt.data, response->pkt.length);
  memcpy(data.data + 4, auth, (20 - 4));
  memcpy(data.data + response->pkt.length, secret, strlen(secret));
  retval = krb5_c_make_checksum(ctx, 7, ((void *)0), 0, &data, &hash);
  free(data.data);
  if (retval != 0)
    return retval;
  memcpy(rauth, hash.contents, (20 - 4));
  krb5_free_checksum_contents(ctx, &hash);
  return 0;
}

c_fn static krad_packet * packet_new(void) {
  krad_packet * pkt;
  pkt = calloc(1, (sizeof(krad_packet)));
  if (pkt == ((void *)0))
    return ((void *)0);
  pkt->pkt = make_data(pkt->buffer, (sizeof((pkt->buffer))));
  return pkt;
}

c_fn static krb5_error_code packet_set_attrset(krb5_context ctx, const char * secret, krad_packet * pkt) {
  krb5_data tmp;
  tmp = make_data(((unsigned char *)(&(&(pkt)->pkt)->data[20])), pkt->pkt.length - 20);
  return kr_attrset_decode(ctx, &tmp, secret, ((uchar *)(&(&(pkt)->pkt)->data[4])), &pkt->attrset);
}

c_fn static inline krb5_boolean requires_msgauth(const char * secret, krad_code code) {
  if (*secret == '\x00')
    return 0;
  return code == 1 || code == 2 || code == 3 || code == 11;
}

c_fn static inline krb5_boolean has_pkt_msgauth(const krad_packet * pkt) {
  return krad_attrset_get(pkt->attrset, 80, 0) != ((void *)0);
}

c_fn static const uint8_t * lookup_msgauth_addr(const krad_packet * pkt) {
  size_t i;
  uint8_t * p;
  i = 20;
  while (i + 2 < pkt->pkt.length) {
    p = (uint8_t *)(&(&pkt->pkt)->data[i]);
    if (*p == 80)
      return p;
    i += p[1];
  }
  return ((void *)0);
}

c_fn static krb5_error_code calculate_mac(const char * secret, const krad_packet * pkt, const uint8_t * auth, uint8_t * mac_out) {
  const uint8_t * msgauth_attr;
  const uint8_t * msgauth_end;
  const uint8_t * pkt_end;
  krb5_crypto_iov input[5];
  krb5_data ksecr;
  krb5_data mac;
  static const uint8_t zeroed_msgauth[18] = { 80, (2 + 16) };
  msgauth_attr = lookup_msgauth_addr(pkt);
  if (msgauth_attr == ((void *)0))
    return 22;
  msgauth_end = msgauth_attr + (2 + 16);
  pkt_end = (const uint8_t *)pkt->pkt.data + pkt->pkt.length;
  input[0].flags = 2;
  input[0].data = make_data(pkt->pkt.data, 4);
  input[1].flags = 2;
  input[1].data = make_data((uint8_t *)auth, (20 - 4));
  input[2].flags = 2;
  input[2].data = make_data(((unsigned char *)(&(&(pkt)->pkt)->data[20])), msgauth_attr - ((unsigned char *)(&(&(pkt)->pkt)->data[20])));
  input[3].flags = 2;
  input[3].data = make_data((uint8_t *)zeroed_msgauth, (2 + 16));
  input[4].flags = 2;
  input[4].data = make_data((uint8_t *)msgauth_end, pkt_end - msgauth_end);
  mac = make_data(mac_out, 16);
  ksecr = string2data((char *)secret);
  return k5_hmac_md5(&ksecr, input, 5, &mac);
}

c_fn ssize_t krad_packet_bytes_needed(const krb5_data * buffer) {
  size_t len;
  if (buffer->length < 4)
    return 4 - buffer->length;
  len = load_16_be((&(buffer)->data[2]));
  if (len > 4096)
    return -1;
  return (buffer->length > len) ? 0 : len - buffer->length;
}

c_fn void krad_packet_free(krad_packet * pkt) {
  if (pkt)
    krad_attrset_free(pkt->attrset);
  free(pkt);
}

c_fn krb5_error_code krad_packet_new_request(krb5_context ctx, const char * secret, krad_code code, const krad_attrset * set, krad_packet_iter_cb cb, void * data, krad_packet * * request) {
  krb5_error_code retval;
  krad_packet * pkt;
  uchar id;
  size_t attrset_len;
  krb5_boolean msgauth_required;
  pkt = packet_new();
  if (pkt == ((void *)0)) {
    if (cb != ((void *)0))
      (*cb)(data, 1);
    return 12;
  }
  retval = id_generate(ctx, cb, data, &id);
  if (retval != 0)
    goto error;
  (*(uchar *)(&(&(pkt)->pkt)->data[1])) = id;
  retval = auth_generate_random(ctx, ((uchar *)(&(&(pkt)->pkt)->data[4])));
  if (retval != 0)
    goto error;
  msgauth_required = (*secret != '\x00' && code == 1);
  retval = kr_attrset_encode(set, secret, ((uchar *)(&(&(pkt)->pkt)->data[4])), msgauth_required, ((unsigned char *)(&(&(pkt)->pkt)->data[20])), &attrset_len);
  if (retval != 0)
    goto error;
  pkt->pkt.length = attrset_len + 20;
  (*(krad_code *)(&(&(pkt)->pkt)->data[0])) = code;
  store_16_be(pkt->pkt.length, (&(&(pkt)->pkt)->data[2]));
  if (msgauth_required) {
    retval = calculate_mac(secret, pkt, ((uchar *)(&(&(pkt)->pkt)->data[4])), ((unsigned char *)(&(&(pkt)->pkt)->data[20])) + 2);
    if (retval != 0)
      goto error;
  }
  retval = packet_set_attrset(ctx, secret, pkt);
  if (retval != 0)
    goto error;
  *request = pkt;
  return 0;
  error:
  free(pkt);
  return retval;
}

c_fn krb5_error_code krad_packet_new_response(krb5_context ctx, const char * secret, krad_code code, const krad_attrset * set, const krad_packet * request, krad_packet * * response) {
  krb5_error_code retval;
  krad_packet * pkt;
  size_t attrset_len;
  krb5_boolean msgauth_required;
  pkt = packet_new();
  if (pkt == ((void *)0))
    return 12;
  msgauth_required = requires_msgauth(secret, code);
  retval = kr_attrset_encode(set, secret, ((uchar *)(&(&(request)->pkt)->data[4])), msgauth_required, ((unsigned char *)(&(&(pkt)->pkt)->data[20])), &attrset_len);
  if (retval != 0)
    goto error;
  pkt->pkt.length = attrset_len + 20;
  (*(krad_code *)(&(&(pkt)->pkt)->data[0])) = code;
  (*(uchar *)(&(&(pkt)->pkt)->data[1])) = (*(uchar *)(&(&(request)->pkt)->data[1]));
  store_16_be(pkt->pkt.length, (&(&(pkt)->pkt)->data[2]));
  retval = auth_generate_response(ctx, secret, pkt, ((uchar *)(&(&(request)->pkt)->data[4])), ((uchar *)(&(&(pkt)->pkt)->data[4])));
  if (retval != 0)
    goto error;
  if (msgauth_required) {
    retval = calculate_mac(secret, pkt, ((uchar *)(&(&(request)->pkt)->data[4])), ((unsigned char *)(&(&(pkt)->pkt)->data[20])) + 2);
    if (retval != 0)
      goto error;
  }
  retval = packet_set_attrset(ctx, secret, pkt);
  if (retval != 0)
    goto error;
  *response = pkt;
  return 0;
  error:
  free(pkt);
  return retval;
}

c_fn static krb5_error_code verify_msgauth(const char * secret, const krad_packet * pkt, const uint8_t * auth) {
  uint8_t mac[16];
  const krb5_data * msgauth;
  krb5_error_code retval;
  msgauth = krad_packet_get_attr(pkt, 80, 0);
  if (msgauth == ((void *)0))
    return 61;
  retval = calculate_mac(secret, pkt, auth, mac);
  if (retval)
    return retval;
  if (msgauth->length != 16)
    return 90;
  if (k5_bcmp(mac, msgauth->data, 16) != 0)
    return 74;
  return 0;
}

c_fn static krb5_error_code decode_packet(krb5_context ctx, const char * secret, const krb5_data * buffer, krad_packet * * pkt) {
  krb5_error_code retval;
  krad_packet * tmp;
  krb5_ui_2 len;
  tmp = packet_new();
  if (tmp == ((void *)0)) {
    retval = 12;
    goto error;
  }
  retval = (buffer->length < 20) ? 90 : 0;
  if (retval != 0)
    goto error;
  len = load_16_be((&(buffer)->data[2]));
  retval = (len < 20) ? 74 : 0;
  if (retval != 0)
    goto error;
  retval = (len > buffer->length || len > tmp->pkt.length) ? 74 : 0;
  if (retval != 0)
    goto error;
  tmp->pkt.length = len;
  memcpy(tmp->pkt.data, buffer->data, len);
  retval = packet_set_attrset(ctx, secret, tmp);
  if (retval != 0)
    goto error;
  *pkt = tmp;
  return 0;
  error:
  krad_packet_free(tmp);
  return retval;
}

c_fn krb5_error_code krad_packet_decode_request(krb5_context ctx, const char * secret, const krb5_data * buffer, krad_packet_iter_cb cb, void * data, const krad_packet * * duppkt, krad_packet * * reqpkt) {
  const krad_packet * tmp = ((void *)0);
  krad_packet * req;
  krb5_error_code retval;
  retval = decode_packet(ctx, secret, buffer, &req);
  if (retval)
    return retval;
  if (has_pkt_msgauth(req)) {
    retval = verify_msgauth(secret, req, ((uchar *)(&(&(req)->pkt)->data[4])));
    if (retval) {
      krad_packet_free(req);
      return retval;
    }
  }
  if (cb != ((void *)0)) {
    for (tmp = (*cb)(data, 0); tmp != ((void *)0); tmp = (*cb)(data, 0)) {
      if ((*(uchar *)(&(&(req)->pkt)->data[1])) == (*(uchar *)(&(&(tmp)->pkt)->data[1])))
        break;
    }
    if (tmp != ((void *)0))
      (*cb)(data, 1);
  }
  *reqpkt = req;
  *duppkt = tmp;
  return 0;
}

c_fn krb5_error_code krad_packet_decode_response(krb5_context ctx, const char * secret, const krb5_data * buffer, krad_packet_iter_cb cb, void * data, const krad_packet * * reqpkt, krad_packet * * rsppkt) {
  uchar auth[16];
  const krad_packet * tmp = ((void *)0);
  krb5_error_code retval;
  retval = decode_packet(ctx, secret, buffer, rsppkt);
  if (cb != ((void *)0) && retval == 0) {
    for (tmp = (*cb)(data, 0); tmp != ((void *)0); tmp = (*cb)(data, 0)) {
      if ((*(uchar *)(&(&(*rsppkt)->pkt)->data[1])) != (*(uchar *)(&(&(tmp)->pkt)->data[1])))
        continue;
      retval = auth_generate_response(ctx, secret, *rsppkt, ((uchar *)(&(&(tmp)->pkt)->data[4])), auth);
      if (retval != 0) {
        krad_packet_free(*rsppkt);
        break;
      }
      if (k5_bcmp(((uchar *)(&(&(*rsppkt)->pkt)->data[4])), auth, (sizeof((auth)))) != 0)
        continue;
      if (has_pkt_msgauth(*rsppkt)) {
        if (verify_msgauth(secret, *rsppkt, ((uchar *)(&(&(tmp)->pkt)->data[4]))) != 0)
          continue;
      }
      break;
    }
  }
  if (cb != ((void *)0) && (retval != 0 || tmp != ((void *)0)))
    (*cb)(data, 1);
  *reqpkt = tmp;
  return retval;
}

c_fn const krb5_data * krad_packet_encode(const krad_packet * pkt) {
  return &pkt->pkt;
}

c_fn krad_code krad_packet_get_code(const krad_packet * pkt) {
  if (pkt == ((void *)0))
    return 0;
  return (*(krad_code *)(&(&(pkt)->pkt)->data[0]));
}

c_fn const krb5_data * krad_packet_get_attr(const krad_packet * pkt, krad_attr type, size_t indx) {
  return krad_attrset_get(pkt->attrset, type, indx);
}

c_tu_end sourceTU

end Krb5.LibKrad.Packet
