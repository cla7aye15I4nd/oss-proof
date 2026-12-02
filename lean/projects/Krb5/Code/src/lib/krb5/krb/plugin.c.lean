import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibKrb5Krb.Plugin

open C99

c_tu_begin sourceTU "src/lib/krb5/krb/plugin.c"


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

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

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

c_pp "extern int asprintf(char **restrict, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int asprintf(char * * __ptr, const char * __fmt, ...);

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

c_proto long k5_path_join(const char * path1, const char * path2, char * * path_out);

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

c_proto long profile_get_values(profile_t profile, const char *const * names, char * * * ret_values);

c_proto void profile_free_list(char * * list);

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

c_proto long krb5int_open_plugin(const char * arg0, struct plugin_file_handle * * arg1, struct errinfo * arg2);

c_proto void krb5int_close_plugin(struct plugin_file_handle * arg0);

c_typedef void (*c2lean_fp_1)(void);

c_proto long krb5int_get_plugin_func(struct plugin_file_handle * arg0, const char * arg1, c2lean_fp_1 *arg2, struct errinfo * arg3);

c_fwd struct plugin_mapping;

c_struct plugin_interface {
  struct plugin_mapping * * modules;
  krb5_boolean configured;
};

c_proto krb5_error_code k5_plugin_load(krb5_context context, int interface_id, const char * modname, krb5_plugin_initvt_fn * module);

c_proto krb5_error_code k5_plugin_load_all(krb5_context context, int interface_id, krb5_plugin_initvt_fn * * modules);

c_proto void k5_plugin_free_modules(krb5_context context, krb5_plugin_initvt_fn * modules);

c_proto krb5_error_code k5_plugin_register(krb5_context context, int interface_id, const char * modname, krb5_plugin_initvt_fn module);

c_proto krb5_error_code k5_plugin_register_dyn(krb5_context context, int interface_id, const char * modname, const char * modsubdir);

c_proto void k5_plugin_free_context(krb5_context context);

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

c_struct plugin_mapping {
  char * modname;
  char * dyn_path;
  struct plugin_file_handle * dyn_handle;
  krb5_plugin_initvt_fn module;
};

c_global const char * interface_names[13] = {
  "pwqual", "kadm5_hook", "clpreauth", "kdcpreauth", "ccselect", "localauth", "hostrealm", "audit",
  "tls", "kdcauthdata", "certauth", "kadm5_auth", "kdcpolicy"
};

c_fn static inline struct plugin_interface * get_interface(krb5_context context, int id) {
  if (context == ((void *)0) || id < 0 || id >= 13)
    return ((void *)0);
  return &context->plugins[id];
}

c_fn static void free_plugin_mapping(struct plugin_mapping * map) {
  if (map == ((void *)0))
    return;
  free(map->modname);
  free(map->dyn_path);
  if (map->dyn_handle != ((void *)0))
    krb5int_close_plugin(map->dyn_handle);
  free(map);
}

c_fn static void free_mapping_list(struct plugin_mapping * * list) {
  struct plugin_mapping * * mp;
  for (mp = list; mp != ((void *)0) && *mp != ((void *)0); mp++)
    free_plugin_mapping(*mp);
  free(list);
}

c_fn static krb5_error_code make_plugin_mapping(krb5_context context, const char * name, size_t namelen, const char * path, krb5_plugin_initvt_fn module, struct plugin_mapping * * map_out) {
  krb5_error_code ret;
  struct plugin_mapping * map = ((void *)0);
  map = k5alloc((sizeof((*map))), &ret);
  if (map == ((void *)0))
    return ret;
  map->modname = k5memdup0(name, namelen, &ret);
  if (map->modname == ((void *)0))
    goto oom;
  if (path != ((void *)0)) {
    if (k5_path_join(context->plugin_base_dir, path, &map->dyn_path))
      goto oom;
  }
  map->module = module;
  *map_out = map;
  return 0;
  oom:
  free_plugin_mapping(map);
  return 12;
}

c_fn static krb5_error_code register_module(krb5_context context, struct plugin_interface * interface, const char * modname, const char * dyn_path, krb5_plugin_initvt_fn module) {
  struct plugin_mapping * * list;
  size_t count;
  list = interface->modules;
  for (count = 0; list != ((void *)0) && list[count] != ((void *)0); count++)
    ;
  list = realloc(interface->modules, (count + 2) * (sizeof((*list))));
  if (list == ((void *)0))
    return 12;
  list[count] = list[count + 1] = ((void *)0);
  interface->modules = list;
  return make_plugin_mapping(context, modname, strlen(modname), dyn_path, module, &list[count]);
}

c_fn static krb5_error_code parse_modstr(krb5_context context, const char * modstr, struct plugin_mapping * * map_out) {
  const char * sep;
  *map_out = ((void *)0);
  sep = (const char *)(strchr(modstr, ':'));
  if (sep == ((void *)0)) {
    krb5_set_error_message(context, (-1750600191L), dcgettext("mit-krb5", "Invalid module specifier %s", 5), modstr);
    return (-1750600191L);
  }
  return make_plugin_mapping(context, modstr, sep - modstr, sep + 1, ((void *)0), map_out);
}

c_fn static krb5_boolean find_in_list(char * * list, const char * value) {
  for (; *list != ((void *)0); list++) {
    if (strcmp(*list, value) == 0)
      return 1;
  }
  return 0;
}

c_fn static krb5_error_code get_profile_var(krb5_context context, int id, const char * varname, char * * * out) {
  krb5_error_code ret;
  const char * path[4];
  *out = ((void *)0);
  path[0] = "plugins";
  path[1] = interface_names[id];
  path[2] = varname;
  path[3] = ((void *)0);
  ret = profile_get_values(context->profile, path, out);
  return (ret == (-1429577725L)) ? 0 : ret;
}

c_fn static krb5_error_code make_full_list(krb5_context context, char * * modstrs, struct plugin_mapping * * * list_inout) {
  krb5_error_code ret = 0;
  size_t count;
  size_t pos;
  size_t i;
  size_t j;
  struct plugin_mapping * * list;
  struct plugin_mapping * * mp;
  char * * mod;
  for (count = 0; modstrs[count] != ((void *)0); count++)
    ;
  for (mp = *list_inout; mp != ((void *)0) && *mp != ((void *)0); mp++, count++)
    ;
  list = calloc(count + 1, (sizeof((*list))));
  if (list == ((void *)0))
    return 12;
  for (mod = modstrs, pos = 0; *mod != ((void *)0); mod++, pos++) {
    ret = parse_modstr(context, *mod, &list[pos]);
    if (ret != 0) {
      free_mapping_list(list);
      return ret;
    }
  }
  for (mp = *list_inout; mp != ((void *)0) && *mp != ((void *)0); mp++, pos++)
    list[pos] = *mp;
  ((void)(sizeof((__assert_single_arg(pos == count)))), __c_stmt_expr({ if (pos == count) { } else __assert_fail("pos == count", "plugin.c", 235, __PRETTY_FUNCTION__); }));
  for (i = 0, pos = 0; i < count; i++) {
    for (j = 0; j < pos; j++) {
      if (strcmp(list[i]->modname, list[j]->modname) == 0) {
        free_plugin_mapping(list[i]);
        break;
      }
    }
    if (j == pos)
      list[pos++] = list[i];
  }
  list[pos] = ((void *)0);
  free(*list_inout);
  *list_inout = list;
  return 0;
}

c_fn static void remove_disabled_modules(struct plugin_mapping * * list, char * * disable) {
  struct plugin_mapping * * in;
  struct plugin_mapping * * out;
  out = list;
  for (in = list; *in != ((void *)0); in++) {
    if (find_in_list(disable, (*in)->modname))
      free_plugin_mapping(*in);
    else
      *out++ = *in;
  }
  *out = ((void *)0);
}

c_fn static void filter_enabled_modules(struct plugin_mapping * * list, char * * enable) {
  size_t count;
  size_t i;
  size_t pos = 0;
  struct plugin_mapping * tmp;
  for (count = 0; list[count] != ((void *)0); count++)
    ;
  for (; *enable != ((void *)0); enable++) {
    for (i = pos; i < count; i++) {
      if (strcmp(list[i]->modname, *enable) == 0) {
        tmp = list[pos];
        list[pos++] = list[i];
        list[i] = tmp;
        break;
      }
    }
  }
  for (i = pos; i < count; i++)
    free_plugin_mapping(list[i]);
  list[pos] = ((void *)0);
}

c_fn static krb5_error_code configure_interface(krb5_context context, int id) {
  krb5_error_code ret;
  struct plugin_interface * interface = &context->plugins[id];
  char * * modstrs = ((void *)0);
  char * * enable = ((void *)0);
  char * * disable = ((void *)0);
  if (interface->configured)
    return 0;
  ((void)(sizeof((__assert_single_arg((sizeof((interface_names))) / (sizeof((*interface_names))) == 13)))), __c_stmt_expr({ if ((sizeof((interface_names))) / (sizeof((*interface_names))) == 13) { } else __assert_fail("sizeof(interface_names) / sizeof(*interface_names) == PLUGIN_NUM_INTERFACES", "plugin.c", 314, __PRETTY_FUNCTION__); }));
  ret = get_profile_var(context, id, "module", &modstrs);
  if (ret)
    goto cleanup;
  ret = get_profile_var(context, id, "disable", &disable);
  if (ret)
    goto cleanup;
  ret = get_profile_var(context, id, "enable_only", &enable);
  if (ret)
    goto cleanup;
  if (modstrs != ((void *)0)) {
    ret = make_full_list(context, modstrs, &interface->modules);
    if (ret)
      goto cleanup;
  }
  if (disable != ((void *)0))
    remove_disabled_modules(interface->modules, disable);
  if (enable != ((void *)0))
    filter_enabled_modules(interface->modules, enable);
  cleanup:
  profile_free_list(modstrs);
  profile_free_list(enable);
  profile_free_list(disable);
  return ret;
}

c_fn static void load_if_needed(krb5_context context, struct plugin_mapping * map, const char * iname) {
  krb5_error_code ret;
  char * symname = ((void *)0);
  struct plugin_file_handle * handle = ((void *)0);
  void (*initvt_fn)(void);
  if (map->module != ((void *)0) || map->dyn_path == ((void *)0))
    return;
  if (asprintf(&symname, "%s_%s_initvt", iname, map->modname) < 0)
    return;
  ret = krb5int_open_plugin(map->dyn_path, &handle, &context->err);
  if (ret) {
    do {
      if (context->trace_callback != ((void *)0))
        krb5int_trace(context, "Error loading plugin module {str}: {kerr}", map->modname, ret);
    } while (0);
    goto err;
  }
  ret = krb5int_get_plugin_func(handle, symname, &initvt_fn, &context->err);
  if (ret) {
    do {
      if (context->trace_callback != ((void *)0))
        krb5int_trace(context, "Error initializing module {str}: {kerr}", map->modname, ret);
    } while (0);
    goto err;
  }
  free(symname);
  map->dyn_handle = handle;
  map->module = (krb5_plugin_initvt_fn)initvt_fn;
  return;
  err:
  if (handle != ((void *)0))
    krb5int_close_plugin(handle);
  free(symname);
  free(map->dyn_path);
  map->dyn_path = ((void *)0);
}

c_fn krb5_error_code k5_plugin_load(krb5_context context, int interface_id, const char * modname, krb5_plugin_initvt_fn * module) {
  krb5_error_code ret;
  struct plugin_interface * interface = get_interface(context, interface_id);
  struct plugin_mapping * * mp;
  struct plugin_mapping * map;
  if (interface == ((void *)0))
    return 22;
  ret = configure_interface(context, interface_id);
  if (ret != 0)
    return ret;
  for (mp = interface->modules; mp != ((void *)0) && *mp != ((void *)0); mp++) {
    map = *mp;
    if (strcmp(map->modname, modname) == 0) {
      load_if_needed(context, map, interface_names[interface_id]);
      if (map->module != ((void *)0)) {
        *module = map->module;
        return 0;
      }
      break;
    }
  }
  krb5_set_error_message(context, (-1750600190L), dcgettext("mit-krb5", "Could not find %s plugin module named '%s'", 5), interface_names[interface_id], modname);
  return (-1750600190L);
}

c_fn krb5_error_code k5_plugin_load_all(krb5_context context, int interface_id, krb5_plugin_initvt_fn * * modules) {
  krb5_error_code ret;
  struct plugin_interface * interface = get_interface(context, interface_id);
  struct plugin_mapping * * mp;
  struct plugin_mapping * map;
  krb5_plugin_initvt_fn * list;
  size_t count;
  if (interface == ((void *)0))
    return 22;
  ret = configure_interface(context, interface_id);
  if (ret != 0)
    return ret;
  mp = interface->modules;
  for (count = 0; mp != ((void *)0) && mp[count] != ((void *)0); count++)
    ;
  list = calloc(count + 1, (sizeof((*list))));
  if (list == ((void *)0))
    return 12;
  count = 0;
  for (mp = interface->modules; mp != ((void *)0) && *mp != ((void *)0); mp++) {
    map = *mp;
    load_if_needed(context, map, interface_names[interface_id]);
    if (map->module != ((void *)0))
      list[count++] = map->module;
  }
  *modules = list;
  return 0;
}

c_fn void k5_plugin_free_modules(krb5_context context, krb5_plugin_initvt_fn * modules) {
  free(modules);
}

c_fn krb5_error_code k5_plugin_register(krb5_context context, int interface_id, const char * modname, krb5_plugin_initvt_fn module) {
  struct plugin_interface * interface = get_interface(context, interface_id);
  if (interface == ((void *)0))
    return 22;
  if (interface->configured)
    return 22;
  return register_module(context, interface, modname, ((void *)0), module);
}

c_fn krb5_error_code k5_plugin_register_dyn(krb5_context context, int interface_id, const char * modname, const char * modsubdir) {
  krb5_error_code ret;
  struct plugin_interface * interface = get_interface(context, interface_id);
  char * fname;
  char * path;
  if (interface == ((void *)0) || interface->configured)
    return 22;
  if (asprintf(&fname, "%s%s", modname, ".so-nobuild") < 0)
    return 12;
  ret = k5_path_join(modsubdir, fname, &path);
  free(fname);
  if (ret)
    return ret;
  ret = register_module(context, interface, modname, path, ((void *)0));
  free(path);
  return ret;
}

c_fn void k5_plugin_free_context(krb5_context context) {
  int i;
  for (i = 0; i < 13; i++)
    free_mapping_list(context->plugins[i].modules);
  memset(context->plugins, 0, (sizeof((context->plugins))));
}

c_tu_end sourceTU

end Krb5.LibKrb5Krb.Plugin
