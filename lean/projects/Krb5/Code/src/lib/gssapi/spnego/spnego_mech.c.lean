import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibGssapiSpnego.SpnegoMech

open C99

c_tu_begin sourceTU "src/lib/gssapi/spnego/spnego_mech.c"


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

c_typedef enum { K5_KEY_COM_ERR, K5_KEY_GSS_KRB5_SET_CCACHE_OLD_NAME, K5_KEY_GSS_KRB5_CCACHE_NAME, K5_KEY_GSS_KRB5_ERROR_MESSAGE, K5_KEY_GSS_SPNEGO_STATUS, K5_KEY_MAX } k5_key_t;

c_proto extern int krb5int_key_register(k5_key_t arg0, void (*arg1)(void *));

c_proto extern void * krb5int_getspecific(k5_key_t arg0);

c_proto extern int krb5int_setspecific(k5_key_t arg0, void * arg1);

c_proto extern int krb5int_key_delete(k5_key_t arg0);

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

c_fwd struct _krb5_context;

c_typedef struct _krb5_context * krb5_context;

c_struct _krb5_keyblock {
  krb5_magic magic;
  krb5_enctype enctype;
  unsigned int length;
  krb5_octet * contents;
};

c_typedef struct _krb5_keyblock krb5_keyblock;

c_struct _krb5_authdata {
  krb5_magic magic;
  krb5_authdatatype ad_type;
  unsigned int length;
  krb5_octet * contents;
};

c_typedef struct _krb5_authdata krb5_authdata;

c_typedef krb5_int32 krb5_prompt_type;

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

c_proto void k5_buf_init_fixed(struct k5buf * buf, void * data, size_t space);

c_proto void k5_buf_add_len(struct k5buf * buf, const void * data, size_t len);

c_proto void * k5_buf_get_space(struct k5buf * buf, size_t len);

c_proto int k5_buf_status(struct k5buf * buf);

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

c_struct k5input {
  const unsigned char * ptr;
  size_t len;
  int32_t status;
};

c_fn static inline void k5_input_init(struct k5input * in, const void * ptr, size_t len) {
  in->ptr = ptr;
  in->len = len;
  in->status = 0;
}

c_fn static inline void k5_input_set_status(struct k5input * in, int32_t status) {
  if (!in->status)
    in->status = status;
}

c_fn static inline const unsigned char * k5_input_get_bytes(struct k5input * in, size_t len) {
  if (in->len < len)
    k5_input_set_status(in, 22);
  if (in->status)
    return ((void *)0);
  in->len -= len;
  in->ptr += len;
  return in->ptr - len;
}

c_fn static inline unsigned char k5_input_get_byte(struct k5input * in) {
  const unsigned char * ptr = k5_input_get_bytes(in, 1);
  return (ptr == ((void *)0)) ? '\x00' : *ptr;
}

c_fn static inline uint16_t k5_input_get_uint16_be(struct k5input * in) {
  const unsigned char * ptr = k5_input_get_bytes(in, 2);
  return (ptr == ((void *)0)) ? 0 : load_16_be(ptr);
}

c_fn static inline uint16_t k5_input_get_uint16_le(struct k5input * in) {
  const unsigned char * ptr = k5_input_get_bytes(in, 2);
  return (ptr == ((void *)0)) ? 0 : load_16_le(ptr);
}

c_fn static inline uint16_t k5_input_get_uint16_n(struct k5input * in) {
  const unsigned char * ptr = k5_input_get_bytes(in, 2);
  return (ptr == ((void *)0)) ? 0 : load_16_n(ptr);
}

c_fn static inline uint32_t k5_input_get_uint32_be(struct k5input * in) {
  const unsigned char * ptr = k5_input_get_bytes(in, 4);
  return (ptr == ((void *)0)) ? 0 : load_32_be(ptr);
}

c_fn static inline uint32_t k5_input_get_uint32_le(struct k5input * in) {
  const unsigned char * ptr = k5_input_get_bytes(in, 4);
  return (ptr == ((void *)0)) ? 0 : load_32_le(ptr);
}

c_fn static inline uint32_t k5_input_get_uint32_n(struct k5input * in) {
  const unsigned char * ptr = k5_input_get_bytes(in, 4);
  return (ptr == ((void *)0)) ? 0 : load_32_n(ptr);
}

c_fn static inline uint64_t k5_input_get_uint64_be(struct k5input * in) {
  const unsigned char * ptr = k5_input_get_bytes(in, 8);
  return (ptr == ((void *)0)) ? 0 : load_64_be(ptr);
}

c_fn static inline uint64_t k5_input_get_uint64_le(struct k5input * in) {
  const unsigned char * ptr = k5_input_get_bytes(in, 8);
  return (ptr == ((void *)0)) ? 0 : load_64_le(ptr);
}

c_fn static inline size_t k5_der_len_len(size_t len) {
  size_t llen;
  if (len < 128)
    return 1;
  llen = 1;
  while (len > 0) {
    len >>= 8;
    llen++;
  }
  return llen;
}

c_fn static inline size_t k5_der_value_len(size_t contents_len) {
  return 1 + k5_der_len_len(contents_len) + contents_len;
}

c_fn static inline void k5_der_add_taglen(struct k5buf * buf, uint8_t idbyte, size_t len) {
  uint8_t * p;
  size_t llen = k5_der_len_len(len);
  p = k5_buf_get_space(buf, 1 + llen);
  if (p == ((void *)0))
    return;
  *p++ = idbyte;
  if (len < 128) {
    *p = len;
  } else {
    *p = 128 | (llen - 1);
    p += llen;
    while (len > 0) {
      *.-p = len & 255;
      len >>= 8;
    }
  }
}

c_fn static inline void k5_der_add_value(struct k5buf * buf, uint8_t idbyte, const void * contents, size_t len) {
  k5_der_add_taglen(buf, idbyte, len);
  k5_buf_add_len(buf, contents, len);
}

c_fn static inline _Bool k5_der_get_taglen(struct k5input * in, uint8_t idbyte, size_t * len_out) {
  uint8_t lenbyte;
  uint8_t i;
  size_t len;
  if (in->status || in->len == 0 || *in->ptr != idbyte)
    return 0;
  (void)k5_input_get_byte(in);
  lenbyte = k5_input_get_byte(in);
  if (lenbyte < 128) {
    len = lenbyte;
  } else {
    len = 0;
    for (i = 0; i < (lenbyte & 127); i++) {
      if (len > ((18446744073709551615UL) >> 8)) {
        k5_input_set_status(in, 75);
        return 0;
      }
      len = (len << 8) | k5_input_get_byte(in);
    }
  }
  if (in->status)
    return 0;
  *len_out = len;
  return 1;
}

c_fn static inline _Bool k5_der_get_value(struct k5input * in, uint8_t idbyte, struct k5input * contents_out) {
  size_t len;
  const void * bytes;
  if (!k5_der_get_taglen(in, idbyte, &len))
    return 0;
  bytes = k5_input_get_bytes(in, len);
  if (bytes == ((void *)0))
    return 0;
  k5_input_init(contents_out, bytes, len);
  return 1;
}

c_fwd struct gss_name_struct;

c_typedef struct gss_name_struct * gss_name_t;

c_fwd struct gss_cred_id_struct;

c_typedef struct gss_cred_id_struct * gss_cred_id_t;

c_fwd struct gss_ctx_id_struct;

c_typedef struct gss_ctx_id_struct * gss_ctx_id_t;

c_typedef uint32_t gss_uint32;

c_typedef gss_uint32 OM_uint32;

c_struct gss_OID_desc_struct {
  OM_uint32 length;
  void * elements;
};

c_typedef struct gss_OID_desc_struct gss_OID_desc;

c_typedef struct gss_OID_desc_struct * gss_OID;

c_struct gss_OID_set_desc_struct {
  size_t count;
  gss_OID elements;
};

c_typedef struct gss_OID_set_desc_struct gss_OID_set_desc;

c_typedef struct gss_OID_set_desc_struct * gss_OID_set;

c_struct gss_buffer_desc_struct {
  size_t length;
  void * value;
};

c_typedef struct gss_buffer_desc_struct gss_buffer_desc;

c_typedef struct gss_buffer_desc_struct * gss_buffer_t;

c_struct gss_channel_bindings_struct {
  OM_uint32 initiator_addrtype;
  gss_buffer_desc initiator_address;
  OM_uint32 acceptor_addrtype;
  gss_buffer_desc acceptor_address;
  gss_buffer_desc application_data;
};

c_typedef struct gss_channel_bindings_struct * gss_channel_bindings_t;

c_typedef OM_uint32 gss_qop_t;

c_typedef int gss_cred_usage_t;

c_global extern gss_OID GSS_C_NT_USER_NAME;

c_global extern gss_OID GSS_C_NT_MACHINE_UID_NAME;

c_global extern gss_OID GSS_C_NT_STRING_UID_NAME;

c_global extern gss_OID GSS_C_NT_HOSTBASED_SERVICE;

c_proto OM_uint32 gss_release_cred(OM_uint32 * arg0, gss_cred_id_t * arg1);

c_proto OM_uint32 gss_init_sec_context(OM_uint32 * arg0, gss_cred_id_t arg1, gss_ctx_id_t * arg2, gss_name_t arg3, gss_OID arg4, OM_uint32 arg5, OM_uint32 arg6, gss_channel_bindings_t arg7, gss_buffer_t arg8, gss_OID * arg9, gss_buffer_t arg10, OM_uint32 * arg11, OM_uint32 * arg12);

c_proto OM_uint32 gss_accept_sec_context(OM_uint32 * arg0, gss_ctx_id_t * arg1, gss_cred_id_t arg2, gss_buffer_t arg3, gss_channel_bindings_t arg4, gss_name_t * arg5, gss_OID * arg6, gss_buffer_t arg7, OM_uint32 * arg8, OM_uint32 * arg9, gss_cred_id_t * arg10);

c_proto OM_uint32 gss_process_context_token(OM_uint32 * arg0, gss_ctx_id_t arg1, gss_buffer_t arg2);

c_proto OM_uint32 gss_delete_sec_context(OM_uint32 * arg0, gss_ctx_id_t * arg1, gss_buffer_t arg2);

c_proto OM_uint32 gss_context_time(OM_uint32 * arg0, gss_ctx_id_t arg1, OM_uint32 * arg2);

c_proto OM_uint32 gss_get_mic(OM_uint32 * arg0, gss_ctx_id_t arg1, gss_qop_t arg2, gss_buffer_t arg3, gss_buffer_t arg4);

c_proto OM_uint32 gss_verify_mic(OM_uint32 * arg0, gss_ctx_id_t arg1, gss_buffer_t arg2, gss_buffer_t arg3, gss_qop_t * arg4);

c_proto OM_uint32 gss_wrap(OM_uint32 * arg0, gss_ctx_id_t arg1, int arg2, gss_qop_t arg3, gss_buffer_t arg4, int * arg5, gss_buffer_t arg6);

c_proto OM_uint32 gss_unwrap(OM_uint32 * arg0, gss_ctx_id_t arg1, gss_buffer_t arg2, gss_buffer_t arg3, int * arg4, gss_qop_t * arg5);

c_proto OM_uint32 gss_display_status(OM_uint32 * arg0, OM_uint32 arg1, int arg2, gss_OID arg3, OM_uint32 * arg4, gss_buffer_t arg5);

c_proto OM_uint32 gss_compare_name(OM_uint32 * arg0, gss_name_t arg1, gss_name_t arg2, int * arg3);

c_proto OM_uint32 gss_display_name(OM_uint32 * arg0, gss_name_t arg1, gss_buffer_t arg2, gss_OID * arg3);

c_proto OM_uint32 gss_import_name(OM_uint32 * arg0, gss_buffer_t arg1, gss_OID arg2, gss_name_t * arg3);

c_proto OM_uint32 gss_release_name(OM_uint32 * arg0, gss_name_t * arg1);

c_proto OM_uint32 gss_release_buffer(OM_uint32 * arg0, gss_buffer_t arg1);

c_proto OM_uint32 gss_release_oid_set(OM_uint32 * arg0, gss_OID_set * arg1);

c_proto OM_uint32 gss_inquire_cred(OM_uint32 * arg0, gss_cred_id_t arg1, gss_name_t * arg2, OM_uint32 * arg3, gss_cred_usage_t * arg4, gss_OID_set * arg5);

c_proto OM_uint32 gss_inquire_context(OM_uint32 * arg0, gss_ctx_id_t arg1, gss_name_t * arg2, gss_name_t * arg3, OM_uint32 * arg4, gss_OID * arg5, OM_uint32 * arg6, int * arg7, int * arg8);

c_proto OM_uint32 gss_wrap_size_limit(OM_uint32 * arg0, gss_ctx_id_t arg1, int arg2, gss_qop_t arg3, OM_uint32 arg4, OM_uint32 * arg5);

c_proto OM_uint32 gss_inquire_cred_by_mech(OM_uint32 * arg0, gss_cred_id_t arg1, gss_OID arg2, gss_name_t * arg3, OM_uint32 * arg4, OM_uint32 * arg5, gss_cred_usage_t * arg6);

c_proto OM_uint32 gss_export_sec_context(OM_uint32 * arg0, gss_ctx_id_t * arg1, gss_buffer_t arg2);

c_proto OM_uint32 gss_import_sec_context(OM_uint32 * arg0, gss_buffer_t arg1, gss_ctx_id_t * arg2);

c_proto OM_uint32 gss_create_empty_oid_set(OM_uint32 * arg0, gss_OID_set * arg1);

c_proto OM_uint32 gss_add_oid_set_member(OM_uint32 * arg0, gss_OID arg1, gss_OID_set * arg2);

c_proto OM_uint32 gss_test_oid_set_member(OM_uint32 * arg0, gss_OID arg1, gss_OID_set arg2, int * arg3);

c_proto OM_uint32 gss_duplicate_name(OM_uint32 * arg0, const gss_name_t arg1, gss_name_t * arg2);

c_proto OM_uint32 gss_pseudo_random(OM_uint32 * arg0, gss_ctx_id_t arg1, int arg2, const gss_buffer_t arg3, ssize_t arg4, gss_buffer_t arg5);

c_proto OM_uint32 gss_set_neg_mechs(OM_uint32 * arg0, gss_cred_id_t arg1, const gss_OID_set arg2);

c_typedef const gss_buffer_desc * gss_const_buffer_t;

c_typedef const gss_OID_desc * gss_const_OID;

c_typedef const gss_OID_set_desc * gss_const_OID_set;

c_proto OM_uint32 gss_indicate_mechs_by_attrs(OM_uint32 * arg0, gss_const_OID_set arg1, gss_const_OID_set arg2, gss_const_OID_set arg3, gss_OID_set * arg4);

c_proto OM_uint32 gss_inquire_attrs_for_mech(OM_uint32 * arg0, gss_const_OID arg1, gss_OID_set * arg2, gss_OID_set * arg3);

c_global extern gss_const_OID GSS_C_MA_MECH_NEGO;

c_global extern gss_const_OID GSS_C_MA_DEPRECATED;

c_global extern gss_const_OID GSS_C_MA_NOT_DFLT_MECH;

c_global extern gss_const_OID GSS_C_MA_ITOK_FRAMED;

c_proto OM_uint32 gss_localname(OM_uint32 * minor, const gss_name_t name, gss_const_OID mech_type, gss_buffer_t localname);

c_proto OM_uint32 gss_acquire_cred_with_password(OM_uint32 * arg0, const gss_name_t arg1, const gss_buffer_t arg2, OM_uint32 arg3, const gss_OID_set arg4, gss_cred_usage_t arg5, gss_cred_id_t * arg6, gss_OID_set * arg7, OM_uint32 * arg8);

c_struct gss_buffer_set_desc_struct {
  size_t count;
  gss_buffer_desc * elements;
};

c_typedef struct gss_buffer_set_desc_struct * gss_buffer_set_t;

c_proto OM_uint32 gss_release_buffer_set(OM_uint32 * arg0, gss_buffer_set_t * arg1);

c_proto OM_uint32 gss_inquire_sec_context_by_oid(OM_uint32 * arg0, const gss_ctx_id_t arg1, const gss_OID arg2, gss_buffer_set_t * arg3);

c_proto OM_uint32 gss_inquire_cred_by_oid(OM_uint32 * arg0, const gss_cred_id_t arg1, const gss_OID arg2, gss_buffer_set_t * arg3);

c_proto OM_uint32 gss_set_sec_context_option(OM_uint32 * arg0, gss_ctx_id_t * arg1, const gss_OID arg2, const gss_buffer_t arg3);

c_proto OM_uint32 gss_export_cred(OM_uint32 * arg0, gss_cred_id_t arg1, gss_buffer_t arg2);

c_proto OM_uint32 gss_import_cred(OM_uint32 * arg0, gss_buffer_t arg1, gss_cred_id_t * arg2);

c_proto OM_uint32 gss_set_cred_option(OM_uint32 * arg0, gss_cred_id_t * arg1, const gss_OID arg2, const gss_buffer_t arg3);

c_proto OM_uint32 gss_wrap_aead(OM_uint32 * arg0, gss_ctx_id_t arg1, int arg2, gss_qop_t arg3, gss_buffer_t arg4, gss_buffer_t arg5, int * arg6, gss_buffer_t arg7);

c_proto OM_uint32 gss_unwrap_aead(OM_uint32 * arg0, gss_ctx_id_t arg1, gss_buffer_t arg2, gss_buffer_t arg3, gss_buffer_t arg4, int * arg5, gss_qop_t * arg6);

c_proto OM_uint32 gss_complete_auth_token(OM_uint32 * minor_status, const gss_ctx_id_t context_handle, gss_buffer_t input_message_buffer);

c_struct gss_iov_buffer_desc_struct {
  OM_uint32 type;
  gss_buffer_desc buffer;
};

c_typedef struct gss_iov_buffer_desc_struct gss_iov_buffer_desc;

c_proto OM_uint32 gss_wrap_iov(OM_uint32 * arg0, gss_ctx_id_t arg1, int arg2, gss_qop_t arg3, int * arg4, gss_iov_buffer_desc * arg5, int arg6);

c_proto OM_uint32 gss_unwrap_iov(OM_uint32 * arg0, gss_ctx_id_t arg1, int * arg2, gss_qop_t * arg3, gss_iov_buffer_desc * arg4, int arg5);

c_proto OM_uint32 gss_wrap_iov_length(OM_uint32 * arg0, gss_ctx_id_t arg1, int arg2, gss_qop_t arg3, int * arg4, gss_iov_buffer_desc * arg5, int arg6);

c_proto OM_uint32 gss_get_mic_iov(OM_uint32 * arg0, gss_ctx_id_t arg1, gss_qop_t arg2, gss_iov_buffer_desc * arg3, int arg4);

c_proto OM_uint32 gss_get_mic_iov_length(OM_uint32 * arg0, gss_ctx_id_t arg1, gss_qop_t arg2, gss_iov_buffer_desc * arg3, int arg4);

c_proto OM_uint32 gss_verify_mic_iov(OM_uint32 * arg0, gss_ctx_id_t arg1, gss_qop_t * arg2, gss_iov_buffer_desc * arg3, int arg4);

c_proto OM_uint32 gss_acquire_cred_impersonate_name(OM_uint32 * arg0, const gss_cred_id_t arg1, const gss_name_t arg2, OM_uint32 arg3, const gss_OID_set arg4, gss_cred_usage_t arg5, gss_cred_id_t * arg6, gss_OID_set * arg7, OM_uint32 * arg8);

c_proto OM_uint32 gss_display_name_ext(OM_uint32 * arg0, gss_name_t arg1, gss_OID arg2, gss_buffer_t arg3);

c_proto OM_uint32 gss_inquire_name(OM_uint32 * arg0, gss_name_t arg1, int * arg2, gss_OID * arg3, gss_buffer_set_t * arg4);

c_proto OM_uint32 gss_get_name_attribute(OM_uint32 * arg0, gss_name_t arg1, gss_buffer_t arg2, int * arg3, int * arg4, gss_buffer_t arg5, gss_buffer_t arg6, int * arg7);

c_proto OM_uint32 gss_set_name_attribute(OM_uint32 * arg0, gss_name_t arg1, int arg2, gss_buffer_t arg3, gss_buffer_t arg4);

c_proto OM_uint32 gss_delete_name_attribute(OM_uint32 * arg0, gss_name_t arg1, gss_buffer_t arg2);

c_proto OM_uint32 gss_export_name_composite(OM_uint32 * arg0, gss_name_t arg1, gss_buffer_t arg2);

c_fwd struct gss_any;

c_typedef struct gss_any * gss_any_t;

c_proto OM_uint32 gss_map_name_to_any(OM_uint32 * arg0, gss_name_t arg1, int arg2, gss_buffer_t arg3, gss_any_t * arg4);

c_proto OM_uint32 gss_release_any_name_mapping(OM_uint32 * arg0, gss_name_t arg1, gss_buffer_t arg2, gss_any_t * arg3);

c_proto int gss_oid_equal(gss_const_OID arg0, gss_const_OID arg1);

c_struct gss_key_value_element_struct {
  const char * key;
  const char * value;
};

c_typedef struct gss_key_value_element_struct gss_key_value_element_desc;

c_struct gss_key_value_set_struct {
  OM_uint32 count;
  gss_key_value_element_desc * elements;
};

c_typedef struct gss_key_value_set_struct gss_key_value_set_desc;

c_typedef const gss_key_value_set_desc * gss_const_key_value_set_t;

c_proto OM_uint32 gss_acquire_cred_from(OM_uint32 * arg0, gss_name_t arg1, OM_uint32 arg2, gss_OID_set arg3, gss_cred_usage_t arg4, gss_const_key_value_set_t arg5, gss_cred_id_t * arg6, gss_OID_set * arg7, OM_uint32 * arg8);

c_proto OM_uint32 gssspi_query_mechanism_info(OM_uint32 * minor_status, gss_const_OID mech_oid, unsigned char * auth_scheme);

c_global extern gss_const_OID GSS_C_MA_NEGOEX_AND_SPNEGO;

c_fn static inline void gssalloc_free(void * value) {
  free(value);
}

c_fn static inline void * gssalloc_malloc(size_t size) {
  return malloc(size);
}

c_fn static inline void * gssalloc_calloc(size_t count, size_t size) {
  return calloc(count, size);
}

c_fn static inline void * gssalloc_realloc(void * value, size_t size) {
  return realloc(value, size);
}

c_fn static inline char * gssalloc_strdup(const char * str) {
  size_t size = strlen(str) + 1;
  char * copy = gssalloc_malloc(size);
  if (copy) {
    memcpy(copy, str, size);
    copy[size - 1] = '\x00';
  }
  return copy;
}

c_proto int gssint_g_make_string_buffer(const char * str, gss_buffer_t buffer);

c_proto OM_uint32 generic_gss_release_oid(OM_uint32 * arg0, gss_OID * arg1);

c_proto OM_uint32 generic_gss_copy_oid(OM_uint32 * arg0, const gss_OID_desc *const arg1, gss_OID * arg2);

c_proto OM_uint32 generic_gss_test_oid_set_member(OM_uint32 * arg0, const gss_OID_desc *const arg1, gss_OID_set arg2, int * arg3);

c_proto OM_uint32 gssint_mecherrmap_map(OM_uint32 minor, const gss_OID_desc * oid);

c_proto OM_uint32 gssint_mecherrmap_map_errcode(OM_uint32 errcode);

c_fn static inline OM_uint32 k5buf_to_gss(OM_uint32 * minor, struct k5buf * input_k5buf, gss_buffer_t output_buffer) {
  OM_uint32 status = 0;
  if (k5_buf_status(input_k5buf) != 0) {
    *minor = 12;
    return (((OM_uint32)13UL) << 16);
  }
  output_buffer->length = input_k5buf->len;
  output_buffer->value = input_k5buf->data;
  memset(input_k5buf, 0, (sizeof((*input_k5buf))));
  return status;
}

c_proto OM_uint32 generic_gss_copy_oid_set(OM_uint32 * arg0, const gss_OID_set_desc *const arg1, gss_OID_set * arg2);

c_struct gss_name_struct {
  struct gss_name_struct * loopback;
  gss_OID name_type;
  gss_buffer_t external_name;
  gss_OID mech_type;
  gss_name_t mech_name;
};

c_struct gss_cred_id_struct {
  struct gss_cred_id_struct * loopback;
  int count;
  gss_OID mechs_array;
  gss_cred_id_t * cred_array;
};

c_struct gss_config {
  gss_OID_desc mech_type;
  void * context;
  OM_uint32 (*gss_acquire_cred)(OM_uint32 *, gss_name_t, OM_uint32, gss_OID_set, int, gss_cred_id_t *, gss_OID_set *, OM_uint32 *);
  OM_uint32 (*gss_release_cred)(OM_uint32 *, gss_cred_id_t *);
  OM_uint32 (*gss_init_sec_context)(OM_uint32 *, gss_cred_id_t, gss_ctx_id_t *, gss_name_t, gss_OID, OM_uint32, OM_uint32, gss_channel_bindings_t, gss_buffer_t, gss_OID *, gss_buffer_t, OM_uint32 *, OM_uint32 *);
  OM_uint32 (*gss_accept_sec_context)(OM_uint32 *, gss_ctx_id_t *, gss_cred_id_t, gss_buffer_t, gss_channel_bindings_t, gss_name_t *, gss_OID *, gss_buffer_t, OM_uint32 *, OM_uint32 *, gss_cred_id_t *);
  OM_uint32 (*gss_process_context_token)(OM_uint32 *, gss_ctx_id_t, gss_buffer_t);
  OM_uint32 (*gss_delete_sec_context)(OM_uint32 *, gss_ctx_id_t *, gss_buffer_t);
  OM_uint32 (*gss_context_time)(OM_uint32 *, gss_ctx_id_t, OM_uint32 *);
  OM_uint32 (*gss_get_mic)(OM_uint32 *, gss_ctx_id_t, gss_qop_t, gss_buffer_t, gss_buffer_t);
  OM_uint32 (*gss_verify_mic)(OM_uint32 *, gss_ctx_id_t, gss_buffer_t, gss_buffer_t, gss_qop_t *);
  OM_uint32 (*gss_wrap)(OM_uint32 *, gss_ctx_id_t, int, gss_qop_t, gss_buffer_t, int *, gss_buffer_t);
  OM_uint32 (*gss_unwrap)(OM_uint32 *, gss_ctx_id_t, gss_buffer_t, gss_buffer_t, int *, gss_qop_t *);
  OM_uint32 (*gss_display_status)(OM_uint32 *, OM_uint32, int, gss_OID, OM_uint32 *, gss_buffer_t);
  OM_uint32 (*gss_indicate_mechs)(OM_uint32 *, gss_OID_set *);
  OM_uint32 (*gss_compare_name)(OM_uint32 *, gss_name_t, gss_name_t, int *);
  OM_uint32 (*gss_display_name)(OM_uint32 *, gss_name_t, gss_buffer_t, gss_OID *);
  OM_uint32 (*gss_import_name)(OM_uint32 *, gss_buffer_t, gss_OID, gss_name_t *);
  OM_uint32 (*gss_release_name)(OM_uint32 *, gss_name_t *);
  OM_uint32 (*gss_inquire_cred)(OM_uint32 *, gss_cred_id_t, gss_name_t *, OM_uint32 *, int *, gss_OID_set *);
  OM_uint32 (*gss_add_cred)(OM_uint32 *, gss_cred_id_t, gss_name_t, gss_OID, gss_cred_usage_t, OM_uint32, OM_uint32, gss_cred_id_t *, gss_OID_set *, OM_uint32 *, OM_uint32 *);
  OM_uint32 (*gss_export_sec_context)(OM_uint32 *, gss_ctx_id_t *, gss_buffer_t);
  OM_uint32 (*gss_import_sec_context)(OM_uint32 *, gss_buffer_t, gss_ctx_id_t *);
  OM_uint32 (*gss_inquire_cred_by_mech)(OM_uint32 *, gss_cred_id_t, gss_OID, gss_name_t *, OM_uint32 *, OM_uint32 *, gss_cred_usage_t *);
  OM_uint32 (*gss_inquire_names_for_mech)(OM_uint32 *, gss_OID, gss_OID_set *);
  OM_uint32 (*gss_inquire_context)(OM_uint32 *, gss_ctx_id_t, gss_name_t *, gss_name_t *, OM_uint32 *, gss_OID *, OM_uint32 *, int *, int *);
  OM_uint32 (*gss_internal_release_oid)(OM_uint32 *, gss_OID *);
  OM_uint32 (*gss_wrap_size_limit)(OM_uint32 *, gss_ctx_id_t, int, gss_qop_t, OM_uint32, OM_uint32 *);
  OM_uint32 (*gss_localname)(OM_uint32 *, const gss_name_t, gss_const_OID, gss_buffer_t);
  OM_uint32 (*gssspi_authorize_localname)(OM_uint32 *, const gss_name_t, gss_const_buffer_t, gss_const_OID);
  OM_uint32 (*gss_export_name)(OM_uint32 *, const gss_name_t, gss_buffer_t);
  OM_uint32 (*gss_duplicate_name)(OM_uint32 *, const gss_name_t, gss_name_t *);
  OM_uint32 (*gss_store_cred)(OM_uint32 *, const gss_cred_id_t, gss_cred_usage_t, const gss_OID, OM_uint32, OM_uint32, gss_OID_set *, gss_cred_usage_t *);
  OM_uint32 (*gss_inquire_sec_context_by_oid)(OM_uint32 *, const gss_ctx_id_t, const gss_OID, gss_buffer_set_t *);
  OM_uint32 (*gss_inquire_cred_by_oid)(OM_uint32 *, const gss_cred_id_t, const gss_OID, gss_buffer_set_t *);
  OM_uint32 (*gss_set_sec_context_option)(OM_uint32 *, gss_ctx_id_t *, const gss_OID, const gss_buffer_t);
  OM_uint32 (*gssspi_set_cred_option)(OM_uint32 *, gss_cred_id_t *, const gss_OID, const gss_buffer_t);
  OM_uint32 (*gssspi_mech_invoke)(OM_uint32 *, const gss_OID, const gss_OID, gss_buffer_t);
  OM_uint32 (*gss_wrap_aead)(OM_uint32 *, gss_ctx_id_t, int, gss_qop_t, gss_buffer_t, gss_buffer_t, int *, gss_buffer_t);
  OM_uint32 (*gss_unwrap_aead)(OM_uint32 *, gss_ctx_id_t, gss_buffer_t, gss_buffer_t, gss_buffer_t, int *, gss_qop_t *);
  OM_uint32 (*gss_wrap_iov)(OM_uint32 *, gss_ctx_id_t, int, gss_qop_t, int *, gss_iov_buffer_desc *, int);
  OM_uint32 (*gss_unwrap_iov)(OM_uint32 *, gss_ctx_id_t, int *, gss_qop_t *, gss_iov_buffer_desc *, int);
  OM_uint32 (*gss_wrap_iov_length)(OM_uint32 *, gss_ctx_id_t, int, gss_qop_t, int *, gss_iov_buffer_desc *, int);
  OM_uint32 (*gss_complete_auth_token)(OM_uint32 *, const gss_ctx_id_t, gss_buffer_t);
  OM_uint32 (*gss_acquire_cred_impersonate_name)(OM_uint32 *, const gss_cred_id_t, const gss_name_t, OM_uint32, const gss_OID_set, gss_cred_usage_t, gss_cred_id_t *, gss_OID_set *, OM_uint32 *);
  OM_uint32 (*gss_add_cred_impersonate_name)(OM_uint32 *, gss_cred_id_t, const gss_cred_id_t, const gss_name_t, const gss_OID, gss_cred_usage_t, OM_uint32, OM_uint32, gss_cred_id_t *, gss_OID_set *, OM_uint32 *, OM_uint32 *);
  OM_uint32 (*gss_display_name_ext)(OM_uint32 *, gss_name_t, gss_OID, gss_buffer_t);
  OM_uint32 (*gss_inquire_name)(OM_uint32 *, gss_name_t, int *, gss_OID *, gss_buffer_set_t *);
  OM_uint32 (*gss_get_name_attribute)(OM_uint32 *, gss_name_t, gss_buffer_t, int *, int *, gss_buffer_t, gss_buffer_t, int *);
  OM_uint32 (*gss_set_name_attribute)(OM_uint32 *, gss_name_t, int, gss_buffer_t, gss_buffer_t);
  OM_uint32 (*gss_delete_name_attribute)(OM_uint32 *, gss_name_t, gss_buffer_t);
  OM_uint32 (*gss_export_name_composite)(OM_uint32 *, gss_name_t, gss_buffer_t);
  OM_uint32 (*gss_map_name_to_any)(OM_uint32 *, gss_name_t, int, gss_buffer_t, gss_any_t *);
  OM_uint32 (*gss_release_any_name_mapping)(OM_uint32 *, gss_name_t, gss_buffer_t, gss_any_t *);
  OM_uint32 (*gss_pseudo_random)(OM_uint32 *, gss_ctx_id_t, int, const gss_buffer_t, ssize_t, gss_buffer_t);
  OM_uint32 (*gss_set_neg_mechs)(OM_uint32 *, gss_cred_id_t, const gss_OID_set);
  OM_uint32 (*gss_inquire_saslname_for_mech)(OM_uint32 *, const gss_OID, gss_buffer_t, gss_buffer_t, gss_buffer_t);
  OM_uint32 (*gss_inquire_mech_for_saslname)(OM_uint32 *, const gss_buffer_t, gss_OID *);
  OM_uint32 (*gss_inquire_attrs_for_mech)(OM_uint32 *, gss_const_OID, gss_OID_set *, gss_OID_set *);
  OM_uint32 (*gss_acquire_cred_from)(OM_uint32 *, gss_name_t, OM_uint32, gss_OID_set, gss_cred_usage_t, gss_const_key_value_set_t, gss_cred_id_t *, gss_OID_set *, OM_uint32 *);
  OM_uint32 (*gss_store_cred_into)(OM_uint32 *, gss_cred_id_t, gss_cred_usage_t, gss_OID, OM_uint32, OM_uint32, gss_const_key_value_set_t, gss_OID_set *, gss_cred_usage_t *);
  OM_uint32 (*gssspi_acquire_cred_with_password)(OM_uint32 *, const gss_name_t, const gss_buffer_t, OM_uint32, const gss_OID_set, int, gss_cred_id_t *, gss_OID_set *, OM_uint32 *);
  OM_uint32 (*gss_export_cred)(OM_uint32 *, gss_cred_id_t, gss_buffer_t);
  OM_uint32 (*gss_import_cred)(OM_uint32 *, gss_buffer_t, gss_cred_id_t *);
  OM_uint32 (*gssspi_import_sec_context_by_mech)(OM_uint32 *, gss_OID, gss_buffer_t, gss_ctx_id_t *);
  OM_uint32 (*gssspi_import_name_by_mech)(OM_uint32 *, gss_OID, gss_buffer_t, gss_OID, gss_name_t *);
  OM_uint32 (*gssspi_import_cred_by_mech)(OM_uint32 *, gss_OID, gss_buffer_t, gss_cred_id_t *);
  OM_uint32 (*gss_get_mic_iov)(OM_uint32 *, gss_ctx_id_t, gss_qop_t, gss_iov_buffer_desc *, int);
  OM_uint32 (*gss_verify_mic_iov)(OM_uint32 *, gss_ctx_id_t, gss_qop_t *, gss_iov_buffer_desc *, int);
  OM_uint32 (*gss_get_mic_iov_length)(OM_uint32 *, gss_ctx_id_t, gss_qop_t, gss_iov_buffer_desc *, int);
  OM_uint32 (*gssspi_query_meta_data)(OM_uint32 *, gss_const_OID, gss_cred_id_t, gss_ctx_id_t *, const gss_name_t, OM_uint32, gss_buffer_t);
  OM_uint32 (*gssspi_exchange_meta_data)(OM_uint32 *, gss_const_OID, gss_cred_id_t, gss_ctx_id_t *, const gss_name_t, OM_uint32, gss_const_buffer_t);
  OM_uint32 (*gssspi_query_mechanism_info)(OM_uint32 *, gss_const_OID, unsigned char *);
};

c_typedef struct gss_config * gss_mechanism;

c_struct gss_mech_config {
  char * kmodName;
  char * uLibName;
  char * mechNameStr;
  char * optionStr;
  void * dl_handle;
  gss_OID mech_type;
  gss_mechanism mech;
  int priority;
  int freeMech;
  int is_interposer;
  gss_OID int_mech_type;
  gss_mechanism int_mech;
  struct gss_mech_config * next;
};

c_typedef struct gss_mech_config * gss_mech_info;

c_proto gss_mechanism gssint_get_mechanism(gss_const_OID arg0);

c_proto OM_uint32 gssint_get_mech_type(gss_OID arg0, gss_buffer_t arg1);

c_proto int gssint_register_mechinfo(gss_mech_info template);

c_fwd struct spnego_ctx_st;

c_typedef struct spnego_ctx_st * spnego_gss_ctx_id_t;

c_typedef uint8_t auth_scheme[16];

c_typedef uint8_t conversation_id[16];

c_struct negoex_auth_mech {
  struct {
    struct negoex_auth_mech * tqe_next;
    struct negoex_auth_mech * * tqe_prev;
  } links;
  gss_OID oid;
  auth_scheme scheme;
  gss_ctx_id_t mech_context;
  gss_buffer_desc metadata;
  krb5_keyblock key;
  krb5_keyblock verify_key;
  int complete;
  int sent_checksum;
  int verified_checksum;
};

c_proto void negoex_release_context(spnego_gss_ctx_id_t ctx);

c_proto OM_uint32 negoex_add_auth_mech(OM_uint32 * minor, spnego_gss_ctx_id_t ctx, gss_const_OID oid, uint8_t * scheme);

c_proto OM_uint32 negoex_init(OM_uint32 * minor, spnego_gss_ctx_id_t ctx, gss_cred_id_t cred, gss_name_t target_name, OM_uint32 req_flags, OM_uint32 time_req, gss_buffer_t input_token, gss_channel_bindings_t bindings, gss_buffer_t output_token, OM_uint32 * time_rec);

c_proto OM_uint32 negoex_accept(OM_uint32 * minor, spnego_gss_ctx_id_t ctx, gss_cred_id_t cred, gss_buffer_t input_token, gss_channel_bindings_t bindings, gss_buffer_t output_token, OM_uint32 * time_rec, gss_cred_id_t * deleg_cred);

c_typedef enum { NO_TOKEN_SEND, INIT_TOKEN_SEND, CONT_TOKEN_SEND, CHECK_MIC, ERROR_TOKEN_SEND } send_token_flag;

c_typedef void * spnego_token_t;

c_typedef struct {
  gss_cred_id_t mcred;
  gss_OID_set neg_mechs;
  int no_ask_integ;
} spnego_gss_cred_id_rec;

c_typedef spnego_gss_cred_id_rec * spnego_gss_cred_id_t;

c_fwd struct negoex_mech_list;

c_struct negoex_mech_list {
  struct negoex_auth_mech * tqh_first;
  struct negoex_auth_mech * * tqh_last;
};

c_struct spnego_ctx_st {
  OM_uint32 magic_num;
  gss_buffer_desc DER_mechTypes;
  gss_OID_set mech_set;
  gss_OID internal_mech;
  gss_ctx_id_t ctx_handle;
  int mic_reqd;
  int mic_sent;
  int mic_rcvd;
  int firstpass;
  int mech_complete;
  int nego_done;
  int initiate;
  int opened;
  OM_uint32 ctx_flags;
  gss_name_t internal_name;
  gss_OID actual_mech;
  gss_cred_id_t deleg_cred;
  int negoex_step;
  struct k5buf negoex_transcript;
  uint32_t negoex_seqnum;
  conversation_id negoex_conv_id;
  struct negoex_mech_list negoex_mechs;
  krb5_context kctx;
};

c_global extern const gss_OID_desc *const gss_mech_spnego;

c_global extern const gss_OID_set_desc *const gss_mech_set_spnego;

c_proto OM_uint32 spnego_gss_acquire_cred(OM_uint32 * arg0, gss_name_t arg1, OM_uint32 arg2, gss_OID_set arg3, gss_cred_usage_t arg4, gss_cred_id_t * arg5, gss_OID_set * arg6, OM_uint32 * arg7);

c_proto OM_uint32 spnego_gss_release_cred(OM_uint32 * arg0, gss_cred_id_t * arg1);

c_proto OM_uint32 spnego_gss_init_sec_context(OM_uint32 * arg0, gss_cred_id_t arg1, gss_ctx_id_t * arg2, gss_name_t arg3, gss_OID arg4, OM_uint32 arg5, OM_uint32 arg6, gss_channel_bindings_t arg7, gss_buffer_t arg8, gss_OID * arg9, gss_buffer_t arg10, OM_uint32 * arg11, OM_uint32 * arg12);

c_proto OM_uint32 spnego_gss_accept_sec_context(OM_uint32 * arg0, gss_ctx_id_t * arg1, gss_cred_id_t arg2, gss_buffer_t arg3, gss_channel_bindings_t arg4, gss_name_t * arg5, gss_OID * arg6, gss_buffer_t arg7, OM_uint32 * arg8, OM_uint32 * arg9, gss_cred_id_t * arg10);

c_proto OM_uint32 spnego_gss_compare_name(OM_uint32 * arg0, const gss_name_t arg1, const gss_name_t arg2, int * arg3);

c_proto OM_uint32 spnego_gss_display_name(OM_uint32 * arg0, gss_name_t arg1, gss_buffer_t arg2, gss_OID * arg3);

c_proto OM_uint32 spnego_gss_display_status(OM_uint32 * arg0, OM_uint32 arg1, int arg2, gss_OID arg3, OM_uint32 * arg4, gss_buffer_t arg5);

c_proto OM_uint32 spnego_gss_import_name(OM_uint32 * arg0, gss_buffer_t arg1, gss_OID arg2, gss_name_t * arg3);

c_proto OM_uint32 spnego_gss_release_name(OM_uint32 * arg0, gss_name_t * arg1);

c_proto OM_uint32 spnego_gss_duplicate_name(OM_uint32 * arg0, const gss_name_t arg1, gss_name_t * arg2);

c_proto OM_uint32 spnego_gss_inquire_cred(OM_uint32 * arg0, gss_cred_id_t arg1, gss_name_t * arg2, OM_uint32 * arg3, int * arg4, gss_OID_set * arg5);

c_proto OM_uint32 spnego_gss_inquire_names_for_mech(OM_uint32 * arg0, gss_OID arg1, gss_OID_set * arg2);

c_proto OM_uint32 spnego_gss_unwrap(OM_uint32 * minor_status, gss_ctx_id_t context_handle, gss_buffer_t input_message_buffer, gss_buffer_t output_message_buffer, int * conf_state, gss_qop_t * qop_state);

c_proto OM_uint32 spnego_gss_wrap(OM_uint32 * minor_status, gss_ctx_id_t context_handle, int conf_req_flag, gss_qop_t qop_req, gss_buffer_t input_message_buffer, int * conf_state, gss_buffer_t output_message_buffer);

c_proto OM_uint32 spnego_gss_process_context_token(OM_uint32 * minor_status, const gss_ctx_id_t context_handle, const gss_buffer_t token_buffer);

c_proto OM_uint32 spnego_gss_delete_sec_context(OM_uint32 * minor_status, gss_ctx_id_t * context_handle, gss_buffer_t output_token);

c_proto OM_uint32 spnego_gss_context_time(OM_uint32 * minor_status, const gss_ctx_id_t context_handle, OM_uint32 * time_rec);

c_proto OM_uint32 spnego_gss_export_sec_context(OM_uint32 * minor_status, gss_ctx_id_t * context_handle, gss_buffer_t interprocess_token);

c_proto OM_uint32 spnego_gss_import_sec_context(OM_uint32 * minor_status, const gss_buffer_t interprocess_token, gss_ctx_id_t * context_handle);

c_proto OM_uint32 spnego_gss_inquire_context(OM_uint32 * minor_status, const gss_ctx_id_t context_handle, gss_name_t * src_name, gss_name_t * targ_name, OM_uint32 * lifetime_rec, gss_OID * mech_type, OM_uint32 * ctx_flags, int * locally_initiated, int * opened);

c_proto OM_uint32 spnego_gss_wrap_size_limit(OM_uint32 * minor_status, const gss_ctx_id_t context_handle, int conf_req_flag, gss_qop_t qop_req, OM_uint32 req_output_size, OM_uint32 * max_input_size);

c_proto OM_uint32 spnego_gss_localname(OM_uint32 * minor_status, const gss_name_t pname, const gss_const_OID mech_type, gss_buffer_t localname);

c_proto OM_uint32 spnego_gss_get_mic(OM_uint32 * minor_status, const gss_ctx_id_t context_handle, gss_qop_t qop_req, const gss_buffer_t message_buffer, gss_buffer_t message_token);

c_proto OM_uint32 spnego_gss_verify_mic(OM_uint32 * minor_status, const gss_ctx_id_t context_handle, const gss_buffer_t msg_buffer, const gss_buffer_t token_buffer, gss_qop_t * qop_state);

c_proto OM_uint32 spnego_gss_inquire_sec_context_by_oid(OM_uint32 * minor_status, const gss_ctx_id_t context_handle, const gss_OID desired_object, gss_buffer_set_t * data_set);

c_proto OM_uint32 spnego_gss_inquire_cred_by_oid(OM_uint32 * minor_status, const gss_cred_id_t cred_handle, const gss_OID desired_object, gss_buffer_set_t * data_set);

c_proto OM_uint32 spnego_gss_set_cred_option(OM_uint32 * minor_status, gss_cred_id_t * cred_handle, const gss_OID desired_object, const gss_buffer_t value);

c_proto OM_uint32 spnego_gss_set_sec_context_option(OM_uint32 * minor_status, gss_ctx_id_t * context_handle, const gss_OID desired_object, const gss_buffer_t value);

c_proto int gss_spnegoint_lib_init(void);

c_proto void gss_spnegoint_lib_fini(void);

c_proto OM_uint32 spnego_gss_wrap_aead(OM_uint32 * minor_status, gss_ctx_id_t context_handle, int conf_req_flag, gss_qop_t qop_req, gss_buffer_t input_assoc_buffer, gss_buffer_t input_payload_buffer, int * conf_state, gss_buffer_t output_message_buffer);

c_proto OM_uint32 spnego_gss_unwrap_aead(OM_uint32 * minor_status, gss_ctx_id_t context_handle, gss_buffer_t input_message_buffer, gss_buffer_t input_assoc_buffer, gss_buffer_t output_payload_buffer, int * conf_state, gss_qop_t * qop_state);

c_proto OM_uint32 spnego_gss_wrap_iov(OM_uint32 * minor_status, gss_ctx_id_t context_handle, int conf_req_flag, gss_qop_t qop_req, int * conf_state, gss_iov_buffer_desc * iov, int iov_count);

c_proto OM_uint32 spnego_gss_unwrap_iov(OM_uint32 * minor_status, gss_ctx_id_t context_handle, int * conf_state, gss_qop_t * qop_state, gss_iov_buffer_desc * iov, int iov_count);

c_proto OM_uint32 spnego_gss_wrap_iov_length(OM_uint32 * minor_status, gss_ctx_id_t context_handle, int conf_req_flag, gss_qop_t qop_req, int * conf_state, gss_iov_buffer_desc * iov, int iov_count);

c_proto OM_uint32 spnego_gss_complete_auth_token(OM_uint32 * minor_status, const gss_ctx_id_t context_handle, gss_buffer_t input_message_buffer);

c_proto OM_uint32 spnego_gss_acquire_cred_impersonate_name(OM_uint32 * arg0, const gss_cred_id_t arg1, const gss_name_t arg2, OM_uint32 arg3, const gss_OID_set arg4, gss_cred_usage_t arg5, gss_cred_id_t * arg6, gss_OID_set * arg7, OM_uint32 * arg8);

c_proto OM_uint32 spnego_gss_acquire_cred_with_password(OM_uint32 * minor_status, const gss_name_t desired_name, const gss_buffer_t password, OM_uint32 time_req, const gss_OID_set desired_mechs, gss_cred_usage_t cred_usage, gss_cred_id_t * output_cred_handle, gss_OID_set * actual_mechs, OM_uint32 * time_rec);

c_proto OM_uint32 spnego_gss_display_name_ext(OM_uint32 * minor_status, gss_name_t name, gss_OID display_as_name_type, gss_buffer_t display_name);

c_proto OM_uint32 spnego_gss_inquire_name(OM_uint32 * minor_status, gss_name_t name, int * name_is_MN, gss_OID * MN_mech, gss_buffer_set_t * attrs);

c_proto OM_uint32 spnego_gss_get_name_attribute(OM_uint32 * minor_status, gss_name_t name, gss_buffer_t attr, int * authenticated, int * complete, gss_buffer_t value, gss_buffer_t display_value, int * more);

c_proto OM_uint32 spnego_gss_set_name_attribute(OM_uint32 * minor_status, gss_name_t name, int complete, gss_buffer_t attr, gss_buffer_t value);

c_proto OM_uint32 spnego_gss_delete_name_attribute(OM_uint32 * minor_status, gss_name_t name, gss_buffer_t attr);

c_proto OM_uint32 spnego_gss_export_name_composite(OM_uint32 * minor_status, gss_name_t name, gss_buffer_t exp_composite_name);

c_proto OM_uint32 spnego_gss_map_name_to_any(OM_uint32 * minor_status, gss_name_t name, int authenticated, gss_buffer_t type_id, gss_any_t * output);

c_proto OM_uint32 spnego_gss_release_any_name_mapping(OM_uint32 * minor_status, gss_name_t name, gss_buffer_t type_id, gss_any_t * input);

c_proto OM_uint32 spnego_gss_pseudo_random(OM_uint32 * minor_status, gss_ctx_id_t context, int prf_key, const gss_buffer_t prf_in, ssize_t desired_output_len, gss_buffer_t prf_out);

c_proto OM_uint32 spnego_gss_set_neg_mechs(OM_uint32 * minor_status, gss_cred_id_t cred_handle, const gss_OID_set mech_list);

c_proto OM_uint32 spnego_gss_inquire_mech_for_saslname(OM_uint32 * minor_status, const gss_buffer_t sasl_mech_name, gss_OID * mech_type);

c_proto OM_uint32 spnego_gss_inquire_saslname_for_mech(OM_uint32 * minor_status, const gss_OID desired_mech, gss_buffer_t sasl_mech_name, gss_buffer_t mech_name, gss_buffer_t mech_description);

c_proto OM_uint32 spnego_gss_inquire_attrs_for_mech(OM_uint32 * minor_status, gss_const_OID mech, gss_OID_set * mech_attrs, gss_OID_set * known_mech_attrs);

c_proto OM_uint32 spnego_gss_acquire_cred_from(OM_uint32 * minor_status, const gss_name_t desired_name, OM_uint32 time_req, const gss_OID_set desired_mechs, gss_cred_usage_t cred_usage, gss_const_key_value_set_t cred_store, gss_cred_id_t * output_cred_handle, gss_OID_set * actual_mechs, OM_uint32 * time_rec);

c_proto OM_uint32 spnego_gss_export_cred(OM_uint32 * minor_status, gss_cred_id_t cred_handle, gss_buffer_t token);

c_proto OM_uint32 spnego_gss_import_cred(OM_uint32 * minor_status, gss_buffer_t token, gss_cred_id_t * cred_handle);

c_proto OM_uint32 spnego_gss_get_mic_iov(OM_uint32 * minor_status, gss_ctx_id_t context_handle, gss_qop_t qop_req, gss_iov_buffer_desc * iov, int iov_count);

c_proto OM_uint32 spnego_gss_verify_mic_iov(OM_uint32 * minor_status, gss_ctx_id_t context_handle, gss_qop_t * qop_state, gss_iov_buffer_desc * iov, int iov_count);

c_proto OM_uint32 spnego_gss_get_mic_iov_length(OM_uint32 * minor_status, gss_ctx_id_t context_handle, gss_qop_t qop_req, gss_iov_buffer_desc * iov, int iov_count);

c_typedef const gss_OID_desc * gss_OID_const;

c_proto static spnego_token_t make_spnego_token(const char * arg0);

c_proto static gss_buffer_desc make_err_msg(const char * arg0);

c_proto static int verify_token_header(struct k5input * arg0, gss_OID_const arg1);

c_proto static gss_OID get_mech_oid(OM_uint32 * minor_status, struct k5input * arg1);

c_proto static gss_buffer_t get_octet_string(struct k5input * arg0);

c_proto static gss_OID_set get_mech_set(OM_uint32 * arg0, struct k5input * arg1);

c_proto static OM_uint32 get_req_flags(struct k5input * arg0, OM_uint32 * arg1);

c_proto static OM_uint32 get_available_mechs(OM_uint32 * arg0, gss_name_t arg1, gss_cred_usage_t arg2, gss_const_key_value_set_t arg3, gss_cred_id_t * arg4, gss_OID_set * arg5, OM_uint32 * arg6);

c_proto static OM_uint32 get_negotiable_mechs(OM_uint32 * arg0, spnego_gss_ctx_id_t arg1, spnego_gss_cred_id_t arg2, gss_cred_usage_t arg3);

c_proto static void release_spnego_ctx(spnego_gss_ctx_id_t * arg0);

c_proto static spnego_gss_ctx_id_t create_spnego_ctx(int arg0);

c_proto static int put_mech_set(gss_OID_set mechSet, gss_buffer_t buf);

c_proto static OM_uint32 process_mic(OM_uint32 * arg0, gss_buffer_t arg1, spnego_gss_ctx_id_t arg2, gss_buffer_t * arg3, OM_uint32 * arg4, send_token_flag * arg5);

c_proto static OM_uint32 handle_mic(OM_uint32 * arg0, gss_buffer_t arg1, int arg2, spnego_gss_ctx_id_t arg3, gss_buffer_t * arg4, OM_uint32 * arg5, send_token_flag * arg6);

c_proto static OM_uint32 init_ctx_new(OM_uint32 * arg0, spnego_gss_cred_id_t arg1, send_token_flag * arg2, spnego_gss_ctx_id_t * arg3);

c_proto static OM_uint32 init_ctx_nego(OM_uint32 * arg0, spnego_gss_ctx_id_t arg1, OM_uint32 arg2, gss_OID arg3, gss_buffer_t * arg4, gss_buffer_t * arg5, send_token_flag * arg6);

c_proto static OM_uint32 init_ctx_cont(OM_uint32 * arg0, spnego_gss_ctx_id_t arg1, gss_buffer_t arg2, gss_buffer_t * arg3, gss_buffer_t * arg4, OM_uint32 * arg5, send_token_flag * arg6);

c_proto static OM_uint32 init_ctx_reselect(OM_uint32 * arg0, spnego_gss_ctx_id_t arg1, OM_uint32 arg2, gss_OID arg3, gss_buffer_t * arg4, gss_buffer_t * arg5, send_token_flag * arg6);

c_proto static OM_uint32 init_ctx_call_init(OM_uint32 * arg0, spnego_gss_ctx_id_t arg1, spnego_gss_cred_id_t arg2, OM_uint32 arg3, gss_name_t arg4, OM_uint32 arg5, OM_uint32 arg6, gss_buffer_t arg7, gss_channel_bindings_t arg8, gss_buffer_t arg9, OM_uint32 * arg10, send_token_flag * arg11);

c_proto static OM_uint32 acc_ctx_new(OM_uint32 * arg0, gss_buffer_t arg1, spnego_gss_cred_id_t arg2, gss_buffer_t * arg3, gss_buffer_t * arg4, OM_uint32 * arg5, send_token_flag * arg6, spnego_gss_ctx_id_t * arg7);

c_proto static OM_uint32 acc_ctx_cont(OM_uint32 * arg0, gss_buffer_t arg1, spnego_gss_ctx_id_t arg2, gss_buffer_t * arg3, gss_buffer_t * arg4, OM_uint32 * arg5, send_token_flag * arg6);

c_proto static OM_uint32 acc_ctx_vfy_oid(OM_uint32 * arg0, spnego_gss_ctx_id_t arg1, gss_OID arg2, OM_uint32 * arg3, send_token_flag * arg4);

c_proto static OM_uint32 acc_ctx_call_acc(OM_uint32 * arg0, spnego_gss_ctx_id_t arg1, spnego_gss_cred_id_t arg2, gss_buffer_t arg3, gss_channel_bindings_t arg4, gss_buffer_t arg5, OM_uint32 * arg6, gss_cred_id_t * arg7, OM_uint32 * arg8, send_token_flag * arg9);

c_proto static gss_OID negotiate_mech(spnego_gss_ctx_id_t arg0, gss_OID_set arg1, OM_uint32 * arg2);

c_proto static int make_spnego_tokenInit_msg(spnego_gss_ctx_id_t arg0, int arg1, gss_buffer_t arg2, OM_uint32 arg3, gss_buffer_t arg4, send_token_flag arg5, gss_buffer_t arg6);

c_proto static int make_spnego_tokenTarg_msg(uint8_t arg0, gss_OID arg1, gss_buffer_t arg2, gss_buffer_t arg3, send_token_flag arg4, gss_buffer_t arg5);

c_proto static OM_uint32 get_negTokenInit(OM_uint32 * arg0, gss_buffer_t arg1, gss_buffer_t arg2, gss_OID_set * arg3, OM_uint32 * arg4, gss_buffer_t * arg5, gss_buffer_t * arg6);

c_proto static OM_uint32 get_negTokenResp(OM_uint32 * arg0, struct k5input * arg1, OM_uint32 * arg2, gss_OID * arg3, gss_buffer_t * arg4, gss_buffer_t * arg5);

c_proto static int is_kerb_mech(gss_OID oid);

c_global static const gss_OID_desc spnego_oids[1] = { { 6, "+\x06\x01\x05\x05\x02" } };

c_global const gss_OID_desc *const gss_mech_spnego = spnego_oids + 0;

c_global static const gss_OID_set_desc spnego_oidsets[1] = { { 1, (gss_OID)spnego_oids + 0 } };

c_global const gss_OID_set_desc *const gss_mech_set_spnego = spnego_oidsets + 0;

c_global static gss_OID_desc negoex_mech = { 10, __c_bytes "2b06010401823702021e" };

c_proto static int make_NegHints(OM_uint32 * arg0, gss_buffer_t * arg1);

c_proto static OM_uint32 acc_ctx_hints(OM_uint32 * arg0, spnego_gss_cred_id_t arg1, gss_buffer_t * arg2, OM_uint32 * arg3, send_token_flag * arg4, spnego_gss_ctx_id_t * arg5);

c_global static struct gss_config spnego_mechanism = {
  { 6, "+\x06\x01\x05\x05\x02" }, ((void *)0), spnego_gss_acquire_cred, spnego_gss_release_cred, spnego_gss_init_sec_context, spnego_gss_accept_sec_context, ((void *)0), spnego_gss_delete_sec_context,
  spnego_gss_context_time, spnego_gss_get_mic, spnego_gss_verify_mic, spnego_gss_wrap, spnego_gss_unwrap, spnego_gss_display_status, ((void *)0), spnego_gss_compare_name,
  spnego_gss_display_name, spnego_gss_import_name, spnego_gss_release_name, spnego_gss_inquire_cred, ((void *)0), spnego_gss_export_sec_context, spnego_gss_import_sec_context, ((void *)0),
  spnego_gss_inquire_names_for_mech, spnego_gss_inquire_context, ((void *)0), spnego_gss_wrap_size_limit, spnego_gss_localname, ((void *)0), ((void *)0), spnego_gss_duplicate_name,
  ((void *)0), spnego_gss_inquire_sec_context_by_oid, spnego_gss_inquire_cred_by_oid, spnego_gss_set_sec_context_option, spnego_gss_set_cred_option, ((void *)0), spnego_gss_wrap_aead, spnego_gss_unwrap_aead,
  spnego_gss_wrap_iov, spnego_gss_unwrap_iov, spnego_gss_wrap_iov_length, spnego_gss_complete_auth_token, spnego_gss_acquire_cred_impersonate_name, ((void *)0), spnego_gss_display_name_ext, spnego_gss_inquire_name,
  spnego_gss_get_name_attribute, spnego_gss_set_name_attribute, spnego_gss_delete_name_attribute, spnego_gss_export_name_composite, spnego_gss_map_name_to_any, spnego_gss_release_any_name_mapping, spnego_gss_pseudo_random, spnego_gss_set_neg_mechs,
  spnego_gss_inquire_saslname_for_mech, spnego_gss_inquire_mech_for_saslname, spnego_gss_inquire_attrs_for_mech, spnego_gss_acquire_cred_from, ((void *)0), spnego_gss_acquire_cred_with_password, spnego_gss_export_cred, spnego_gss_import_cred,
  ((void *)0), ((void *)0), ((void *)0), spnego_gss_get_mic_iov, spnego_gss_verify_mic_iov, spnego_gss_get_mic_iov_length, 0, 0,
  0
};

c_fn static int gss_spnegomechglue_init(void) {
  struct gss_mech_config mech_spnego;
  memset(&mech_spnego, 0, (sizeof((mech_spnego))));
  mech_spnego.mech = &spnego_mechanism;
  mech_spnego.mechNameStr = "spnego";
  mech_spnego.mech_type = ((gss_OID)0);
  return gssint_register_mechinfo(&mech_spnego);
}

c_fn int gss_spnegoint_lib_init(void) {
  int err;
  err = krb5int_key_register(K5_KEY_GSS_SPNEGO_STATUS, ((void *)0));
  if (err)
    return err;
  return gss_spnegomechglue_init();
}

c_fn void gss_spnegoint_lib_fini(void) {
  krb5int_key_delete(K5_KEY_GSS_SPNEGO_STATUS);
}

c_fn static OM_uint32 create_spnego_cred(OM_uint32 * minor_status, gss_cred_id_t mcred, spnego_gss_cred_id_t * cred_out) {
  spnego_gss_cred_id_t spcred;
  *cred_out = ((void *)0);
  spcred = calloc(1, (sizeof((*spcred))));
  if (spcred == ((void *)0)) {
    *minor_status = 12;
    return (((OM_uint32)13UL) << 16);
  }
  spcred->mcred = mcred;
  *cred_out = spcred;
  return 0;
}

c_fn OM_uint32 spnego_gss_acquire_cred(OM_uint32 * minor_status, gss_name_t desired_name, OM_uint32 time_req, gss_OID_set desired_mechs, gss_cred_usage_t cred_usage, gss_cred_id_t * output_cred_handle, gss_OID_set * actual_mechs, OM_uint32 * time_rec) {
  return spnego_gss_acquire_cred_from(minor_status, desired_name, time_req, desired_mechs, cred_usage, ((void *)0), output_cred_handle, actual_mechs, time_rec);
}

c_fn OM_uint32 spnego_gss_acquire_cred_from(OM_uint32 * minor_status, const gss_name_t desired_name, OM_uint32 time_req, const gss_OID_set desired_mechs, gss_cred_usage_t cred_usage, gss_const_key_value_set_t cred_store, gss_cred_id_t * output_cred_handle, gss_OID_set * actual_mechs, OM_uint32 * time_rec) {
  OM_uint32 status;
  OM_uint32 tmpmin;
  gss_OID_set amechs;
  gss_cred_id_t mcred = ((void *)0);
  spnego_gss_cred_id_t spcred = ((void *)0);
  ;
  if (actual_mechs)
    *actual_mechs = ((void *)0);
  if (time_rec)
    *time_rec = 0;
  status = create_spnego_cred(minor_status, mcred, &spcred);
  if (status != 0)
    return (status);
  status = get_available_mechs(minor_status, desired_name, cred_usage, cred_store, &mcred, &amechs, time_rec);
  if (actual_mechs && amechs != ((gss_OID_set)0)) {
    (void)generic_gss_copy_oid_set(&tmpmin, amechs, actual_mechs);
  }
  (void)gss_release_oid_set(&tmpmin, &amechs);
  if (status == 0) {
    spcred->mcred = mcred;
    *output_cred_handle = (gss_cred_id_t)spcred;
  } else {
    free(spcred);
    *output_cred_handle = ((gss_cred_id_t)0);
  }
  ;
  return (status);
}

c_fn OM_uint32 spnego_gss_release_cred(OM_uint32 * minor_status, gss_cred_id_t * cred_handle) {
  spnego_gss_cred_id_t spcred = ((void *)0);
  ;
  if (minor_status == ((void *)0) || cred_handle == ((void *)0))
    return ((((OM_uint32)2UL) << 24));
  *minor_status = 0;
  if (*cred_handle == ((gss_cred_id_t)0))
    return (0);
  spcred = (spnego_gss_cred_id_t)*cred_handle;
  *cred_handle = ((gss_cred_id_t)0);
  gss_release_oid_set(minor_status, &spcred->neg_mechs);
  gss_release_cred(minor_status, &spcred->mcred);
  free(spcred);
  ;
  return (0);
}

c_fn static spnego_gss_ctx_id_t create_spnego_ctx(int initiate) {
  spnego_gss_ctx_id_t spnego_ctx = ((void *)0);
  spnego_ctx = malloc((sizeof((*spnego_ctx))));
  if (spnego_ctx == ((void *)0)) {
    return (((void *)0));
  }
  spnego_ctx->magic_num = 4077;
  spnego_ctx->ctx_handle = ((gss_ctx_id_t)0);
  spnego_ctx->mech_set = ((void *)0);
  spnego_ctx->internal_mech = ((void *)0);
  spnego_ctx->DER_mechTypes.length = 0;
  spnego_ctx->DER_mechTypes.value = ((void *)0);
  spnego_ctx->mic_reqd = 0;
  spnego_ctx->mic_sent = 0;
  spnego_ctx->mic_rcvd = 0;
  spnego_ctx->mech_complete = 0;
  spnego_ctx->nego_done = 0;
  spnego_ctx->opened = 0;
  spnego_ctx->initiate = initiate;
  spnego_ctx->internal_name = ((gss_name_t)0);
  spnego_ctx->actual_mech = ((gss_OID)0);
  spnego_ctx->deleg_cred = ((gss_cred_id_t)0);
  spnego_ctx->negoex_step = 0;
  memset(&spnego_ctx->negoex_transcript, 0, (sizeof(struct k5buf)));
  spnego_ctx->negoex_seqnum = 0;
  do {
    (&spnego_ctx->negoex_mechs)->tqh_first = ((void *)0);
    (&spnego_ctx->negoex_mechs)->tqh_last = &(&spnego_ctx->negoex_mechs)->tqh_first;
  } while (0);
  spnego_ctx->kctx = ((void *)0);
  memset(spnego_ctx->negoex_conv_id, 0, 16);
  return (spnego_ctx);
}

c_global static const gss_OID_desc spnego_req_mechlistMIC_oid = { 11, __c_bytes "2b06010401b77d850f0102" };

c_fn static int mech_requires_mechlistMIC(spnego_gss_ctx_id_t sc) {
  OM_uint32 major;
  OM_uint32 minor;
  gss_ctx_id_t ctx = sc->ctx_handle;
  gss_OID oid = (gss_OID)&spnego_req_mechlistMIC_oid;
  gss_buffer_set_t bufs;
  int result;
  major = gss_inquire_sec_context_by_oid(&minor, ctx, oid, &bufs);
  if (major != 0)
    return 0;
  result = (bufs != ((void *)0) && bufs->count == 1 && bufs->elements[0].length == 1 && memcmp(bufs->elements[0].value, "\x01", 1) == 0);
  (void)gss_release_buffer_set(&minor, &bufs);
  return result;
}

c_global static const gss_OID_desc gss_mech_ntlmssp_oid = { 10, __c_bytes "2b06010401823702020a" };

c_global static const gss_OID_desc ntlmssp_reset_crypto_oid = { 11, __c_bytes "2b06010401b77d850f0103" };

c_fn static OM_uint32 ntlmssp_reset_crypto_state(OM_uint32 * minor_status, spnego_gss_ctx_id_t sc, OM_uint32 verify) {
  OM_uint32 major;
  OM_uint32 minor;
  gss_buffer_desc value;
  if (!(((sc->internal_mech)->length == (&gss_mech_ntlmssp_oid)->length) && (memcmp((sc->internal_mech)->elements, (&gss_mech_ntlmssp_oid)->elements, (sc->internal_mech)->length) == 0)))
    return 0;
  value.length = (sizeof((verify)));
  value.value = &verify;
  major = gss_set_sec_context_option(&minor, &sc->ctx_handle, (gss_OID)&ntlmssp_reset_crypto_oid, &value);
  if (major == (((OM_uint32)16UL) << 16))
    return 0;
  *minor_status = minor;
  return major;
}

c_fn static OM_uint32 handle_mic(OM_uint32 * minor_status, gss_buffer_t mic_in, int send_mechtok, spnego_gss_ctx_id_t sc, gss_buffer_t * mic_out, OM_uint32 * negState, send_token_flag * tokflag) {
  OM_uint32 ret;
  ret = (((OM_uint32)13UL) << 16);
  *mic_out = ((gss_buffer_t)0);
  if (mic_in != ((gss_buffer_t)0)) {
    if (sc->mic_rcvd) {
      *negState = 2;
      *tokflag = ERROR_TOKEN_SEND;
      return (((OM_uint32)9UL) << 16);
    }
  } else
    if (sc->mic_reqd && !send_mechtok) {
      *negState = 2;
      *tokflag = ERROR_TOKEN_SEND;
      return (((OM_uint32)9UL) << 16);
    }
  ret = process_mic(minor_status, mic_in, sc, mic_out, negState, tokflag);
  if (ret != 0) {
    return ret;
  }
  if (sc->mic_reqd) {
    ((void)(sizeof((__assert_single_arg(sc->mic_sent || sc->mic_rcvd)))), __c_stmt_expr({ if (sc->mic_sent || sc->mic_rcvd) { } else __assert_fail("sc->mic_sent || sc->mic_rcvd", "spnego_mech.c", 571, __PRETTY_FUNCTION__); }));
  }
  if (sc->mic_sent && sc->mic_rcvd) {
    ret = 0;
    *negState = 0;
    if (*mic_out == ((gss_buffer_t)0)) {
      ((void)(sizeof((__assert_single_arg(!send_mechtok)))), __c_stmt_expr({ if (!send_mechtok) { } else __assert_fail("!send_mechtok", "spnego_mech.c", 581, __PRETTY_FUNCTION__); }));
      *tokflag = NO_TOKEN_SEND;
    } else {
      *tokflag = CONT_TOKEN_SEND;
    }
  } else
    if (sc->mic_reqd) {
      *negState = 1;
      ret = (1 << (0 + 0));
    } else
      if (*negState == 0) {
        ret = 0;
      } else {
        ret = (1 << (0 + 0));
      }
  return ret;
}

c_fn static OM_uint32 process_mic(OM_uint32 * minor_status, gss_buffer_t mic_in, spnego_gss_ctx_id_t sc, gss_buffer_t * mic_out, OM_uint32 * negState, send_token_flag * tokflag) {
  OM_uint32 ret;
  OM_uint32 tmpmin;
  gss_qop_t qop_state;
  gss_buffer_desc tmpmic = { 0, ((void *)0) };
  ret = (((OM_uint32)13UL) << 16);
  if (mic_in != ((gss_buffer_t)0)) {
    ret = gss_verify_mic(minor_status, sc->ctx_handle, &sc->DER_mechTypes, mic_in, &qop_state);
    if (ret == 0)
      ret = ntlmssp_reset_crypto_state(minor_status, sc, 1);
    if (ret != 0) {
      *negState = 2;
      *tokflag = ERROR_TOKEN_SEND;
      return ret;
    }
    sc->mic_reqd = 1;
    sc->mic_rcvd = 1;
  }
  if (sc->mic_reqd && !sc->mic_sent) {
    ret = gss_get_mic(minor_status, sc->ctx_handle, 0, &sc->DER_mechTypes, &tmpmic);
    if (ret == 0)
      ret = ntlmssp_reset_crypto_state(minor_status, sc, 0);
    if (ret != 0) {
      gss_release_buffer(&tmpmin, &tmpmic);
      *tokflag = NO_TOKEN_SEND;
      return ret;
    }
    *mic_out = malloc((sizeof(gss_buffer_desc)));
    if (*mic_out == ((gss_buffer_t)0)) {
      gss_release_buffer(&tmpmin, &tmpmic);
      *tokflag = NO_TOKEN_SEND;
      return (((OM_uint32)13UL) << 16);
    }
    **mic_out = tmpmic;
    sc->mic_sent = 1;
  }
  return 0;
}

c_fn static OM_uint32 init_ctx_new(OM_uint32 * minor_status, spnego_gss_cred_id_t spcred, send_token_flag * tokflag, spnego_gss_ctx_id_t * sc_out) {
  OM_uint32 ret;
  spnego_gss_ctx_id_t sc = ((void *)0);
  *sc_out = ((void *)0);
  sc = create_spnego_ctx(1);
  if (sc == ((void *)0))
    return (((OM_uint32)13UL) << 16);
  ret = get_negotiable_mechs(minor_status, sc, spcred, 1);
  if (ret != 0)
    goto cleanup;
  sc->internal_mech = &sc->mech_set->elements[0];
  if (put_mech_set(sc->mech_set, &sc->DER_mechTypes) < 0) {
    ret = (((OM_uint32)13UL) << 16);
    goto cleanup;
  }
  sc->ctx_handle = ((gss_ctx_id_t)0);
  *sc_out = sc;
  sc = ((void *)0);
  *tokflag = INIT_TOKEN_SEND;
  ret = 0;
  cleanup:
  release_spnego_ctx(&sc);
  return ret;
}

c_fn static OM_uint32 init_ctx_cont(OM_uint32 * minor_status, spnego_gss_ctx_id_t sc, gss_buffer_t buf, gss_buffer_t * responseToken, gss_buffer_t * mechListMIC, OM_uint32 * acc_negState, send_token_flag * tokflag) {
  OM_uint32 ret;
  OM_uint32 tmpmin;
  gss_OID supportedMech = ((gss_OID)0);
  struct k5input in;
  *acc_negState = 4294967295UL;
  *tokflag = ERROR_TOKEN_SEND;
  if (buf == ((gss_buffer_t)0) || (buf->length > 0 && buf->value == ((void *)0))) {
    *tokflag = NO_TOKEN_SEND;
    return (((OM_uint32)9UL) << 16);
  }
  k5_input_init(&in, buf->value, buf->length);
  ret = get_negTokenResp(minor_status, &in, acc_negState, &supportedMech, responseToken, mechListMIC);
  if (ret != 0)
    goto cleanup;
  if (*acc_negState == 2 && *responseToken == ((gss_buffer_t)0)) {
    if (!sc->nego_done) {
      *minor_status = 536870916;
      (*(minor_status) = gssint_mecherrmap_map_errcode(*(minor_status)));
      ret = (((OM_uint32)1UL) << 16);
    } else {
      ret = (((OM_uint32)13UL) << 16);
    }
    *tokflag = NO_TOKEN_SEND;
    goto cleanup;
  }
  if (!sc->nego_done) {
    ret = init_ctx_nego(minor_status, sc, *acc_negState, supportedMech, responseToken, mechListMIC, tokflag);
  } else
    if ((!sc->mech_complete && *responseToken == ((gss_buffer_t)0)) || (sc->mech_complete && *responseToken != ((gss_buffer_t)0))) {
      ret = (((OM_uint32)9UL) << 16);
    } else
      if (!sc->mech_complete || (sc->mic_reqd && (sc->ctx_flags & 32))) {
        *tokflag = CONT_TOKEN_SEND;
        ret = 0;
      } else {
        *tokflag = NO_TOKEN_SEND;
        ret = 0;
      }
  cleanup:
  if (supportedMech != ((gss_OID)0))
    generic_gss_release_oid(&tmpmin, &supportedMech);
  return ret;
}

c_fn static OM_uint32 init_ctx_nego(OM_uint32 * minor_status, spnego_gss_ctx_id_t sc, OM_uint32 acc_negState, gss_OID supportedMech, gss_buffer_t * responseToken, gss_buffer_t * mechListMIC, send_token_flag * tokflag) {
  OM_uint32 ret;
  *tokflag = ERROR_TOKEN_SEND;
  ret = (((OM_uint32)9UL) << 16);
  if (supportedMech == ((gss_OID)0))
    supportedMech = sc->internal_mech;
  if (!(is_kerb_mech(supportedMech) && is_kerb_mech(sc->internal_mech)) && !(((supportedMech)->length == (sc->internal_mech)->length) && (memcmp((supportedMech)->elements, (sc->internal_mech)->elements, (supportedMech)->length) == 0))) {
    ret = init_ctx_reselect(minor_status, sc, acc_negState, supportedMech, responseToken, mechListMIC, tokflag);
  } else
    if (*responseToken == ((gss_buffer_t)0)) {
      if (sc->mech_complete) {
        *tokflag = NO_TOKEN_SEND;
        ret = 0;
      } else {
        *minor_status = 536870917;
        (*(minor_status) = gssint_mecherrmap_map_errcode(*(minor_status)));
        ret = (((OM_uint32)9UL) << 16);
      }
    } else
      if ((*responseToken)->length == 0 && sc->mech_complete) {
        *tokflag = NO_TOKEN_SEND;
        ret = 0;
      } else
        if (sc->mech_complete) {
          ret = (((OM_uint32)9UL) << 16);
        } else {
          *tokflag = CONT_TOKEN_SEND;
          ret = 0;
        }
  sc->nego_done = 1;
  return ret;
}

c_fn static OM_uint32 init_ctx_reselect(OM_uint32 * minor_status, spnego_gss_ctx_id_t sc, OM_uint32 acc_negState, gss_OID supportedMech, gss_buffer_t * responseToken, gss_buffer_t * mechListMIC, send_token_flag * tokflag) {
  OM_uint32 tmpmin;
  size_t i;
  gss_delete_sec_context(&tmpmin, &sc->ctx_handle, ((gss_buffer_t)0));
  for (i = 0; i < sc->mech_set->count; i++) {
    if ((((supportedMech)->length == (&sc->mech_set->elements[i])->length) && (memcmp((supportedMech)->elements, (&sc->mech_set->elements[i])->elements, (supportedMech)->length) == 0)))
      break;
  }
  if (i == sc->mech_set->count)
    return (((OM_uint32)9UL) << 16);
  sc->internal_mech = &sc->mech_set->elements[i];
  if (acc_negState == 1) {
    if (!(((supportedMech)->length == (&gss_mech_ntlmssp_oid)->length) && (memcmp((supportedMech)->elements, (&gss_mech_ntlmssp_oid)->elements, (supportedMech)->length) == 0)))
      return (((OM_uint32)9UL) << 16);
  } else
    if (acc_negState != 3) {
      return (((OM_uint32)9UL) << 16);
    }
  sc->mech_complete = 0;
  sc->mic_reqd = (acc_negState == 3);
  *tokflag = CONT_TOKEN_SEND;
  return 0;
}

c_fn static OM_uint32 init_ctx_call_init(OM_uint32 * minor_status, spnego_gss_ctx_id_t sc, spnego_gss_cred_id_t spcred, OM_uint32 acc_negState, gss_name_t target_name, OM_uint32 req_flags, OM_uint32 time_req, gss_buffer_t mechtok_in, gss_channel_bindings_t bindings, gss_buffer_t mechtok_out, OM_uint32 * time_rec, send_token_flag * send_token) {
  OM_uint32 ret;
  OM_uint32 tmpret;
  OM_uint32 tmpmin;
  OM_uint32 mech_req_flags;
  gss_cred_id_t mcred;
  mcred = (spcred == ((void *)0)) ? ((gss_cred_id_t)0) : spcred->mcred;
  mech_req_flags = req_flags;
  if (spcred == ((void *)0) || !spcred->no_ask_integ)
    mech_req_flags |= 32;
  if (gss_oid_equal(sc->internal_mech, &negoex_mech)) {
    ret = negoex_init(minor_status, sc, mcred, target_name, mech_req_flags, time_req, mechtok_in, bindings, mechtok_out, time_rec);
  } else {
    ret = gss_init_sec_context(minor_status, mcred, &sc->ctx_handle, target_name, sc->internal_mech, mech_req_flags, time_req, bindings, mechtok_in, &sc->actual_mech, mechtok_out, &sc->ctx_flags, time_rec);
  }
  if (acc_negState == 2 && !((ret) & ((((OM_uint32)255UL) << 24) | (((OM_uint32)255UL) << 16)))) {
    ret = (((OM_uint32)9UL) << 16);
    goto fail;
  }
  if (ret == 0) {
    sc->mech_complete = 1;
    if (*send_token == CONT_TOKEN_SEND && mechtok_out->length == 0 && (!sc->mic_reqd || !(sc->ctx_flags & 32)))
      *send_token = NO_TOKEN_SEND;
    return 0;
  }
  if (ret == (1 << (0 + 0)))
    return 0;
  if (*send_token != INIT_TOKEN_SEND) {
    *send_token = ERROR_TOKEN_SEND;
    return ret;
  }
  gssalloc_free(sc->mech_set->elements->elements);
  memmove(sc->mech_set->elements, sc->mech_set->elements + 1, .-sc->mech_set->count * (sizeof((*sc->mech_set->elements))));
  if (sc->mech_set->count == 0)
    goto fail;
  gss_release_buffer(&tmpmin, &sc->DER_mechTypes);
  if (put_mech_set(sc->mech_set, &sc->DER_mechTypes) < 0)
    goto fail;
  gss_delete_sec_context(&tmpmin, &sc->ctx_handle, ((gss_buffer_t)0));
  tmpret = init_ctx_call_init(&tmpmin, sc, spcred, acc_negState, target_name, req_flags, time_req, mechtok_in, bindings, mechtok_out, time_rec, send_token);
  if (((tmpret) != 0 && (tmpret) != (1 << (0 + 0))))
    goto fail;
  *minor_status = tmpmin;
  return tmpret;
  fail:
  *send_token = NO_TOKEN_SEND;
  return ret;
}

c_fn OM_uint32 spnego_gss_init_sec_context(OM_uint32 * minor_status, gss_cred_id_t claimant_cred_handle, gss_ctx_id_t * context_handle, gss_name_t target_name, gss_OID mech_type, OM_uint32 req_flags, OM_uint32 time_req, gss_channel_bindings_t bindings, gss_buffer_t input_token, gss_OID * actual_mech, gss_buffer_t output_token, OM_uint32 * ret_flags, OM_uint32 * time_rec) {
  send_token_flag send_token = NO_TOKEN_SEND;
  OM_uint32 tmpmin;
  OM_uint32 ret;
  OM_uint32 negState = 4294967295UL;
  OM_uint32 acc_negState;
  gss_buffer_t mechtok_in;
  gss_buffer_t mechListMIC_in;
  gss_buffer_t mechListMIC_out;
  gss_buffer_desc mechtok_out = { 0, ((void *)0) };
  spnego_gss_cred_id_t spcred = ((void *)0);
  spnego_gss_ctx_id_t spnego_ctx = ((void *)0);
  ;
  mechtok_in = mechListMIC_out = mechListMIC_in = ((gss_buffer_t)0);
  if (minor_status != ((void *)0))
    *minor_status = 0;
  if (output_token != ((gss_buffer_t)0)) {
    output_token->length = 0;
    output_token->value = ((void *)0);
  }
  if (minor_status == ((void *)0) || output_token == ((gss_buffer_t)0) || context_handle == ((void *)0))
    return (((OM_uint32)2UL) << 24);
  if (actual_mech != ((void *)0))
    *actual_mech = ((gss_OID)0);
  if (time_rec != ((void *)0))
    *time_rec = 0;
  spcred = (spnego_gss_cred_id_t)claimant_cred_handle;
  spnego_ctx = (spnego_gss_ctx_id_t)*context_handle;
  if (spnego_ctx == ((void *)0)) {
    ret = init_ctx_new(minor_status, spcred, &send_token, &spnego_ctx);
    if (ret != 0)
      goto cleanup;
    *context_handle = (gss_ctx_id_t)spnego_ctx;
    acc_negState = 4294967295UL;
  } else {
    ret = init_ctx_cont(minor_status, spnego_ctx, input_token, &mechtok_in, &mechListMIC_in, &acc_negState, &send_token);
    if (ret != 0)
      goto cleanup;
  }
  if (!spnego_ctx->mech_complete) {
    ret = init_ctx_call_init(minor_status, spnego_ctx, spcred, acc_negState, target_name, req_flags, time_req, mechtok_in, bindings, &mechtok_out, time_rec, &send_token);
    if (ret != 0)
      goto cleanup;
    if (mech_requires_mechlistMIC(spnego_ctx))
      spnego_ctx->mic_reqd = 1;
  }
  negState = 1;
  if (spnego_ctx->mech_complete && (spnego_ctx->ctx_flags & 32)) {
    ret = handle_mic(minor_status, mechListMIC_in, (mechtok_out.length != 0), spnego_ctx, &mechListMIC_out, &negState, &send_token);
    if (((ret) != 0 && (ret) != (1 << (0 + 0))))
      goto cleanup;
  }
  if (ret_flags != ((void *)0))
    *ret_flags = spnego_ctx->ctx_flags & ~128;
  ret = (send_token == NO_TOKEN_SEND || negState == 0) ? 0 : (1 << (0 + 0));
  cleanup:
  if (send_token == INIT_TOKEN_SEND) {
    if (make_spnego_tokenInit_msg(spnego_ctx, 0, mechListMIC_out, req_flags, &mechtok_out, send_token, output_token) < 0) {
      ret = (((OM_uint32)13UL) << 16);
    }
  } else
    if (send_token != NO_TOKEN_SEND) {
      if (send_token == ERROR_TOKEN_SEND)
        negState = 2;
      if (make_spnego_tokenTarg_msg(negState, ((gss_OID)0), &mechtok_out, mechListMIC_out, send_token, output_token) < 0) {
        ret = (((OM_uint32)13UL) << 16);
      }
    }
  gss_release_buffer(&tmpmin, &mechtok_out);
  if (ret == 0) {
    spnego_ctx->opened = 1;
    if (actual_mech != ((void *)0))
      *actual_mech = spnego_ctx->actual_mech;
    if (time_rec != ((void *)0) && *time_rec == 0) {
      (void)gss_context_time(&tmpmin, spnego_ctx->ctx_handle, time_rec);
    }
  } else
    if (ret != (1 << (0 + 0))) {
      if (spnego_ctx != ((void *)0)) {
        gss_delete_sec_context(&tmpmin, &spnego_ctx->ctx_handle, ((gss_buffer_t)0));
        release_spnego_ctx(&spnego_ctx);
      }
      *context_handle = ((gss_ctx_id_t)0);
    }
  if (mechtok_in != ((gss_buffer_t)0)) {
    gss_release_buffer(&tmpmin, mechtok_in);
    free(mechtok_in);
  }
  if (mechListMIC_in != ((gss_buffer_t)0)) {
    gss_release_buffer(&tmpmin, mechListMIC_in);
    free(mechListMIC_in);
  }
  if (mechListMIC_out != ((gss_buffer_t)0)) {
    gss_release_buffer(&tmpmin, mechListMIC_out);
    free(mechListMIC_out);
  }
  return ret;
}

c_global static const gss_OID_desc gss_mech_krb5_oid = { 9, __c_bytes "2a864886f712010202" };

c_global static const gss_OID_desc gss_mech_krb5_wrong_oid = { 9, __c_bytes "2a864882f712010202" };

c_fn static int make_NegHints(OM_uint32 * minor_status, gss_buffer_t * outbuf) {
  OM_uint32 major_status;
  size_t hint_len;
  size_t tlen;
  uint8_t * t;
  const char * hintname = "not_defined_in_RFC4178@please_ignore";
  const size_t hintname_len = strlen(hintname);
  struct k5buf buf;
  *outbuf = ((gss_buffer_t)0);
  major_status = (((OM_uint32)13UL) << 16);
  hint_len = k5_der_value_len(hintname_len);
  tlen = k5_der_value_len(hint_len);
  t = gssalloc_malloc(tlen);
  if (t == ((void *)0)) {
    *minor_status = 12;
    goto errout;
  }
  k5_buf_init_fixed(&buf, t, tlen);
  k5_der_add_taglen(&buf, 160 | 0, hint_len);
  k5_der_add_value(&buf, 27, hintname, hintname_len);
  ((void)(sizeof((__assert_single_arg(buf.len == tlen)))), __c_stmt_expr({ if (buf.len == tlen) { } else __assert_fail("buf.len == tlen", "spnego_mech.c", 1201, __PRETTY_FUNCTION__); }));
  *outbuf = (gss_buffer_t)malloc((sizeof(gss_buffer_desc)));
  if (*outbuf == ((void *)0)) {
    *minor_status = 12;
    goto errout;
  }
  (*outbuf)->value = (void *)t;
  (*outbuf)->length = tlen;
  t = ((void *)0);
  *minor_status = 0;
  major_status = 0;
  errout:
  if (t != ((void *)0)) {
    free(t);
  }
  return (major_status);
}

c_fn static OM_uint32 acc_ctx_hints(OM_uint32 * minor_status, spnego_gss_cred_id_t spcred, gss_buffer_t * mechListMIC, OM_uint32 * negState, send_token_flag * return_token, spnego_gss_ctx_id_t * sc_out) {
  OM_uint32 ret;
  spnego_gss_ctx_id_t sc = ((void *)0);
  *mechListMIC = ((gss_buffer_t)0);
  *return_token = NO_TOKEN_SEND;
  *negState = 2;
  *minor_status = 0;
  *sc_out = ((void *)0);
  ret = make_NegHints(minor_status, mechListMIC);
  if (ret != 0)
    goto cleanup;
  sc = create_spnego_ctx(0);
  if (sc == ((void *)0)) {
    ret = (((OM_uint32)13UL) << 16);
    goto cleanup;
  }
  ret = get_negotiable_mechs(minor_status, sc, spcred, 2);
  if (ret != 0)
    goto cleanup;
  if (put_mech_set(sc->mech_set, &sc->DER_mechTypes) < 0) {
    ret = (((OM_uint32)13UL) << 16);
    goto cleanup;
  }
  sc->internal_mech = ((gss_OID)0);
  *negState = 1;
  *return_token = INIT_TOKEN_SEND;
  sc->firstpass = 1;
  *sc_out = sc;
  sc = ((void *)0);
  ret = 0;
  cleanup:
  release_spnego_ctx(&sc);
  return ret;
}

c_fn static OM_uint32 acc_ctx_new(OM_uint32 * minor_status, gss_buffer_t buf, spnego_gss_cred_id_t spcred, gss_buffer_t * mechToken, gss_buffer_t * mechListMIC, OM_uint32 * negState, send_token_flag * return_token, spnego_gss_ctx_id_t * sc_out) {
  OM_uint32 tmpmin;
  OM_uint32 ret;
  OM_uint32 req_flags;
  gss_OID_set mechTypes;
  gss_buffer_desc der_mechTypes;
  gss_OID mech_wanted;
  spnego_gss_ctx_id_t sc = ((void *)0);
  ret = (((OM_uint32)9UL) << 16);
  der_mechTypes.length = 0;
  der_mechTypes.value = ((void *)0);
  *mechToken = *mechListMIC = ((gss_buffer_t)0);
  mechTypes = ((gss_OID_set)0);
  *return_token = ERROR_TOKEN_SEND;
  *negState = 2;
  *minor_status = 0;
  ret = get_negTokenInit(minor_status, buf, &der_mechTypes, &mechTypes, &req_flags, mechToken, mechListMIC);
  if (ret != 0) {
    goto cleanup;
  }
  sc = create_spnego_ctx(0);
  if (sc == ((void *)0)) {
    ret = (((OM_uint32)13UL) << 16);
    *return_token = NO_TOKEN_SEND;
    goto cleanup;
  }
  ret = get_negotiable_mechs(minor_status, sc, spcred, 2);
  if (ret != 0) {
    *return_token = NO_TOKEN_SEND;
    goto cleanup;
  }
  mech_wanted = negotiate_mech(sc, mechTypes, negState);
  if (*negState == 2) {
    ret = (((OM_uint32)1UL) << 16);
    goto cleanup;
  }
  sc->internal_mech = mech_wanted;
  sc->DER_mechTypes = der_mechTypes;
  der_mechTypes.length = 0;
  der_mechTypes.value = ((void *)0);
  if (*negState == 3)
    sc->mic_reqd = 1;
  *return_token = INIT_TOKEN_SEND;
  sc->firstpass = 1;
  *sc_out = sc;
  sc = ((void *)0);
  ret = 0;
  cleanup:
  release_spnego_ctx(&sc);
  gss_release_oid_set(&tmpmin, &mechTypes);
  if (der_mechTypes.length != 0)
    gss_release_buffer(&tmpmin, &der_mechTypes);
  return ret;
}

c_fn static OM_uint32 acc_ctx_cont(OM_uint32 * minstat, gss_buffer_t buf, spnego_gss_ctx_id_t sc, gss_buffer_t * responseToken, gss_buffer_t * mechListMIC, OM_uint32 * negState, send_token_flag * return_token) {
  OM_uint32 ret;
  OM_uint32 tmpmin;
  gss_OID supportedMech;
  struct k5input in;
  ret = (((OM_uint32)9UL) << 16);
  *negState = 2;
  *minstat = 0;
  supportedMech = ((gss_OID)0);
  *return_token = ERROR_TOKEN_SEND;
  *responseToken = *mechListMIC = ((gss_buffer_t)0);
  k5_input_init(&in, buf->value, buf->length);
  if (in.len > 0 && *in.ptr == 96) {
    ret = verify_token_header(&in, gss_mech_spnego);
    if (ret) {
      *minstat = ret;
      return (((OM_uint32)9UL) << 16);
    }
  }
  ret = get_negTokenResp(minstat, &in, negState, &supportedMech, responseToken, mechListMIC);
  if (ret != 0)
    goto cleanup;
  if (*responseToken == ((gss_buffer_t)0) && *mechListMIC == ((gss_buffer_t)0)) {
    ret = (((OM_uint32)9UL) << 16);
    goto cleanup;
  }
  if (supportedMech != ((gss_OID)0)) {
    ret = (((OM_uint32)9UL) << 16);
    goto cleanup;
  }
  sc->firstpass = 0;
  *negState = 1;
  *return_token = CONT_TOKEN_SEND;
  cleanup:
  if (supportedMech != ((gss_OID)0)) {
    generic_gss_release_oid(&tmpmin, &supportedMech);
  }
  return ret;
}

c_fn static OM_uint32 acc_ctx_vfy_oid(OM_uint32 * minor_status, spnego_gss_ctx_id_t sc, gss_OID mechoid, OM_uint32 * negState, send_token_flag * tokflag) {
  OM_uint32 ret;
  OM_uint32 tmpmin;
  gss_mechanism mech = ((void *)0);
  gss_OID_set mech_set = ((gss_OID_set)0);
  int present = 0;
  if ((((sc->internal_mech)->length == (mechoid)->length) && (memcmp((sc->internal_mech)->elements, (mechoid)->elements, (sc->internal_mech)->length) == 0)))
    return 0;
  mech = gssint_get_mechanism(sc->internal_mech);
  if (mech == ((void *)0) || mech->gss_indicate_mechs == ((void *)0)) {
    *minor_status = 536870916;
    (*(minor_status) = gssint_mecherrmap_map_errcode(*(minor_status)));
    *negState = 2;
    *tokflag = ERROR_TOKEN_SEND;
    return (((OM_uint32)1UL) << 16);
  }
  ret = mech->gss_indicate_mechs(minor_status, &mech_set);
  if (ret != 0) {
    *tokflag = NO_TOKEN_SEND;
    (*(minor_status) = gssint_mecherrmap_map(*(minor_status), &(mech)->mech_type));
    goto cleanup;
  }
  ret = gss_test_oid_set_member(minor_status, mechoid, mech_set, &present);
  if (ret != 0)
    goto cleanup;
  if (!present) {
    *minor_status = 536870916;
    (*(minor_status) = gssint_mecherrmap_map_errcode(*(minor_status)));
    *negState = 2;
    *tokflag = ERROR_TOKEN_SEND;
    ret = (((OM_uint32)1UL) << 16);
  }
  cleanup:
  gss_release_oid_set(&tmpmin, &mech_set);
  return ret;
}

c_fn static OM_uint32 acc_ctx_call_acc(OM_uint32 * minor_status, spnego_gss_ctx_id_t sc, spnego_gss_cred_id_t spcred, gss_buffer_t mechtok_in, gss_channel_bindings_t bindings, gss_buffer_t mechtok_out, OM_uint32 * time_rec, gss_cred_id_t * deleg_cred, OM_uint32 * negState, send_token_flag * tokflag) {
  OM_uint32 ret;
  OM_uint32 tmpmin;
  gss_OID_desc mechoid;
  gss_cred_id_t mcred;
  int negoex = gss_oid_equal(sc->internal_mech, &negoex_mech);
  if (sc->ctx_handle == ((gss_ctx_id_t)0) && !negoex) {
    ret = gssint_get_mech_type(&mechoid, mechtok_in);
    if (ret != 0) {
      *tokflag = NO_TOKEN_SEND;
      return ret;
    }
    ret = acc_ctx_vfy_oid(minor_status, sc, &mechoid, negState, tokflag);
    if (ret != 0)
      return ret;
  }
  mcred = (spcred == ((void *)0)) ? ((gss_cred_id_t)0) : spcred->mcred;
  if (negoex) {
    ret = negoex_accept(minor_status, sc, mcred, mechtok_in, bindings, mechtok_out, time_rec, deleg_cred);
  } else {
    (void)gss_release_name(&tmpmin, &sc->internal_name);
    if (deleg_cred != ((void *)0) && *deleg_cred != ((gss_cred_id_t)0))
      (void)gss_release_cred(&tmpmin, deleg_cred);
    ret = gss_accept_sec_context(minor_status, &sc->ctx_handle, mcred, mechtok_in, bindings, &sc->internal_name, &sc->actual_mech, mechtok_out, &sc->ctx_flags, time_rec, deleg_cred);
  }
  if (ret == 0) {
    sc->mech_complete = 1;
    if (!sc->mic_reqd || !(sc->ctx_flags & 32)) {
      *negState = 0;
      ret = 0;
    } else {
      ret = (1 << (0 + 0));
    }
  } else
    if (ret != (1 << (0 + 0))) {
      *negState = 2;
      *tokflag = ERROR_TOKEN_SEND;
    }
  return ret;
}

c_fn OM_uint32 spnego_gss_accept_sec_context(OM_uint32 * minor_status, gss_ctx_id_t * context_handle, gss_cred_id_t verifier_cred_handle, gss_buffer_t input_token, gss_channel_bindings_t bindings, gss_name_t * src_name, gss_OID * mech_type, gss_buffer_t output_token, OM_uint32 * ret_flags, OM_uint32 * time_rec, gss_cred_id_t * delegated_cred_handle) {
  OM_uint32 ret;
  OM_uint32 tmpmin;
  OM_uint32 negState;
  send_token_flag return_token;
  gss_buffer_t mechtok_in;
  gss_buffer_t mic_in;
  gss_buffer_t mic_out;
  gss_buffer_desc mechtok_out = { 0, ((void *)0) };
  gss_cred_id_t * deleg_cred;
  spnego_gss_ctx_id_t sc = ((void *)0);
  spnego_gss_cred_id_t spcred = ((void *)0);
  int sendTokenInit = 0;
  int tmpret;
  mechtok_in = mic_in = mic_out = ((gss_buffer_t)0);
  if (minor_status != ((void *)0))
    *minor_status = 0;
  if (output_token != ((gss_buffer_t)0)) {
    output_token->length = 0;
    output_token->value = ((void *)0);
  }
  if (src_name != ((void *)0))
    *src_name = ((gss_name_t)0);
  if (mech_type != ((void *)0))
    *mech_type = ((gss_OID)0);
  if (time_rec != ((void *)0))
    *time_rec = 0;
  if (ret_flags != ((void *)0))
    *ret_flags = 0;
  if (delegated_cred_handle != ((void *)0))
    *delegated_cred_handle = ((gss_cred_id_t)0);
  if (minor_status == ((void *)0) || output_token == ((gss_buffer_t)0) || context_handle == ((void *)0))
    return (((OM_uint32)2UL) << 24);
  if (input_token == ((gss_buffer_t)0))
    return (((OM_uint32)1UL) << 24);
  sc = (spnego_gss_ctx_id_t)*context_handle;
  spcred = (spnego_gss_cred_id_t)verifier_cred_handle;
  if (sc == ((void *)0) && input_token->length == 0) {
    ret = acc_ctx_hints(minor_status, spcred, &mic_out, &negState, &return_token, &sc);
    if (ret != 0)
      goto cleanup;
    *context_handle = (gss_ctx_id_t)sc;
    sendTokenInit = 1;
    ret = (1 << (0 + 0));
  } else
    if (sc == ((void *)0) || sc->internal_mech == ((gss_OID)0)) {
      if (sc != ((void *)0)) {
        release_spnego_ctx(&sc);
        *context_handle = ((gss_ctx_id_t)0);
      }
      ret = acc_ctx_new(minor_status, input_token, spcred, &mechtok_in, &mic_in, &negState, &return_token, &sc);
      if (ret != 0)
        goto cleanup;
      *context_handle = (gss_ctx_id_t)sc;
      ret = (1 << (0 + 0));
    } else {
      ret = acc_ctx_cont(minor_status, input_token, sc, &mechtok_in, &mic_in, &negState, &return_token);
      if (ret != 0)
        goto cleanup;
      ret = (1 << (0 + 0));
    }
  if (negState != 3 && mechtok_in != ((gss_buffer_t)0)) {
    deleg_cred = (delegated_cred_handle != ((void *)0)) ? &sc->deleg_cred : ((void *)0);
    ret = acc_ctx_call_acc(minor_status, sc, spcred, mechtok_in, bindings, &mechtok_out, time_rec, deleg_cred, &negState, &return_token);
  }
  if (!((ret) != 0 && (ret) != (1 << (0 + 0))) && sc->mech_complete && (sc->ctx_flags & 32)) {
    ret = handle_mic(minor_status, mic_in, (mechtok_out.length != 0), sc, &mic_out, &negState, &return_token);
  }
  if (!((ret) != 0 && (ret) != (1 << (0 + 0))) && ret_flags != ((void *)0))
    *ret_flags = sc->ctx_flags & ~128;
  cleanup:
  if (return_token == INIT_TOKEN_SEND && sendTokenInit) {
    ((void)(sizeof((__assert_single_arg(sc != ((void *)0))))), __c_stmt_expr({ if (sc != ((void *)0)) { } else __assert_fail("sc != NULL", "spnego_mech.c", 1695, __PRETTY_FUNCTION__); }));
    tmpret = make_spnego_tokenInit_msg(sc, 1, mic_out, 0, ((gss_buffer_t)0), return_token, output_token);
    if (tmpret < 0)
      ret = (((OM_uint32)13UL) << 16);
  } else
    if (return_token != NO_TOKEN_SEND && return_token != CHECK_MIC) {
      tmpret = make_spnego_tokenTarg_msg(negState, sc ? sc->internal_mech : ((gss_OID)0), &mechtok_out, mic_out, return_token, output_token);
      if (tmpret < 0)
        ret = (((OM_uint32)13UL) << 16);
    }
  if (ret == 0) {
    sc->opened = 1;
    if (sc->internal_name != ((gss_name_t)0) && src_name != ((void *)0)) {
      *src_name = sc->internal_name;
      sc->internal_name = ((gss_name_t)0);
    }
    if (mech_type != ((void *)0))
      *mech_type = sc->actual_mech;
    if (time_rec != ((void *)0) && *time_rec == 0) {
      (void)gss_context_time(&tmpmin, sc->ctx_handle, time_rec);
    }
    if (delegated_cred_handle != ((void *)0)) {
      *delegated_cred_handle = sc->deleg_cred;
      sc->deleg_cred = ((gss_cred_id_t)0);
    }
  } else
    if (ret != (1 << (0 + 0))) {
      if (sc != ((void *)0)) {
        gss_delete_sec_context(&tmpmin, &sc->ctx_handle, ((gss_buffer_t)0));
        release_spnego_ctx(&sc);
      }
      *context_handle = ((gss_ctx_id_t)0);
    }
  gss_release_buffer(&tmpmin, &mechtok_out);
  if (mechtok_in != ((gss_buffer_t)0)) {
    gss_release_buffer(&tmpmin, mechtok_in);
    free(mechtok_in);
  }
  if (mic_in != ((gss_buffer_t)0)) {
    gss_release_buffer(&tmpmin, mic_in);
    free(mic_in);
  }
  if (mic_out != ((gss_buffer_t)0)) {
    gss_release_buffer(&tmpmin, mic_out);
    free(mic_out);
  }
  return ret;
}

c_struct c2lean_anon_1 {
  OM_uint32 status;
  const char * msg;
};

c_global static struct c2lean_anon_1 msg_table[19] = {
  { 536870913, "SPNEGO cannot find mechanisms to negotiate" }, { 536870914, "SPNEGO failed to acquire creds" }, { 536870915, "SPNEGO acceptor did not select a mechanism" }, { 536870916, "SPNEGO failed to negotiate a mechanism" }, { 536870917, "SPNEGO acceptor did not return a valid token" }, { 536870918, "Invalid NegoEx signature" }, { 536870919, "Invalid NegoEx message type" }, { 536870920, "Invalid NegoEx message size" },
  { 536870921, "Invalid NegoEx conversation ID" }, { 536870928, "NegoEx authentication scheme not found" }, { 536870929, "Missing NegoEx negotiate message" }, { 536870930, "Missing NegoEx authentication protocol request message" }, { 536870931, "No mutually supported NegoEx authentication schemes" }, { 536870932, "No NegoEx verify key" }, { 536870933, "Unknown NegoEx checksum scheme" }, { 536870934, "Invalid NegoEx checksum" },
  { 536870935, "Unsupported critical NegoEx extension" }, { 536870936, "Unsupported NegoEx version" }, { 536870937, "NegoEx message out of sequence" }
};

c_fn OM_uint32 spnego_gss_display_status(OM_uint32 * minor_status, OM_uint32 status_value, int status_type, gss_OID mech_type, OM_uint32 * message_context, gss_buffer_t status_string) {
  OM_uint32 maj = 0;
  const char * msg;
  size_t i;
  int ret;
  *message_context = 0;
  for (i = 0; i < (sizeof((msg_table))) / (sizeof((*msg_table))); i++) {
    if (status_value == msg_table[i].status) {
      msg = dcgettext("mit-krb5", msg_table[i].msg, 5);
      *status_string = make_err_msg(msg);
      return 0;
    }
  }
  if (krb5int_getspecific(K5_KEY_GSS_SPNEGO_STATUS) != ((void *)0)) {
    const char * err = error_message(status_value);
    *status_string = make_err_msg(err);
    return 0;
  }
  ret = krb5int_setspecific(K5_KEY_GSS_SPNEGO_STATUS, &ret);
  if (ret != 0) {
    *minor_status = ret;
    return (((OM_uint32)13UL) << 16);
  }
  maj = gss_display_status(minor_status, status_value, status_type, mech_type, message_context, status_string);
  (void)krb5int_setspecific(K5_KEY_GSS_SPNEGO_STATUS, ((void *)0));
  return maj;
}

c_fn OM_uint32 spnego_gss_import_name(OM_uint32 * minor_status, gss_buffer_t input_name_buffer, gss_OID input_name_type, gss_name_t * output_name) {
  OM_uint32 status;
  ;
  status = gss_import_name(minor_status, input_name_buffer, input_name_type, output_name);
  ;
  return (status);
}

c_fn OM_uint32 spnego_gss_release_name(OM_uint32 * minor_status, gss_name_t * input_name) {
  OM_uint32 status;
  ;
  status = gss_release_name(minor_status, input_name);
  ;
  return (status);
}

c_fn OM_uint32 spnego_gss_duplicate_name(OM_uint32 * minor_status, const gss_name_t input_name, gss_name_t * output_name) {
  OM_uint32 status;
  ;
  status = gss_duplicate_name(minor_status, input_name, output_name);
  ;
  return (status);
}

c_fn OM_uint32 spnego_gss_inquire_cred(OM_uint32 * minor_status, gss_cred_id_t cred_handle, gss_name_t * name, OM_uint32 * lifetime, int * cred_usage, gss_OID_set * mechanisms) {
  OM_uint32 status;
  spnego_gss_cred_id_t spcred = ((void *)0);
  gss_cred_id_t creds = ((gss_cred_id_t)0);
  OM_uint32 tmp_minor_status;
  OM_uint32 initiator_lifetime;
  OM_uint32 acceptor_lifetime;
  ;
  spcred = (spnego_gss_cred_id_t)cred_handle;
  if (spcred == ((void *)0)) {
    status = get_available_mechs(minor_status, ((gss_name_t)0), 0, ((gss_const_key_value_set_t)0), &creds, mechanisms, ((void *)0));
    if (status != 0) {
      ;
      return (status);
    }
    if ((*mechanisms)->count == 0) {
      gss_release_cred(&tmp_minor_status, &creds);
      gss_release_oid_set(&tmp_minor_status, mechanisms);
      ;
      return ((((OM_uint32)10UL) << 16));
    }
    ((void)(sizeof((__assert_single_arg((*mechanisms)->elements != ((void *)0))))), __c_stmt_expr({ if ((*mechanisms)->elements != ((void *)0)) { } else __assert_fail("(*mechanisms)->elements != NULL", "spnego_mech.c", 1942, __PRETTY_FUNCTION__); }));
    status = gss_inquire_cred_by_mech(minor_status, creds, &(*mechanisms)->elements[0], name, &initiator_lifetime, &acceptor_lifetime, cred_usage);
    if (status != 0) {
      gss_release_cred(&tmp_minor_status, &creds);
      ;
      return (status);
    }
    if (lifetime != ((void *)0))
      *lifetime = (*cred_usage == 2) ? acceptor_lifetime : initiator_lifetime;
    gss_release_cred(&tmp_minor_status, &creds);
  } else {
    status = gss_inquire_cred(minor_status, spcred->mcred, name, lifetime, cred_usage, mechanisms);
  }
  ;
  return (status);
}

c_fn OM_uint32 spnego_gss_compare_name(OM_uint32 * minor_status, const gss_name_t name1, const gss_name_t name2, int * name_equal) {
  OM_uint32 status = 0;
  ;
  status = gss_compare_name(minor_status, name1, name2, name_equal);
  ;
  return (status);
}

c_fn OM_uint32 spnego_gss_display_name(OM_uint32 * minor_status, gss_name_t input_name, gss_buffer_t output_name_buffer, gss_OID * output_name_type) {
  OM_uint32 status = 0;
  ;
  status = gss_display_name(minor_status, input_name, output_name_buffer, output_name_type);
  ;
  return (status);
}

c_fn OM_uint32 spnego_gss_inquire_names_for_mech(OM_uint32 * minor_status, gss_OID mechanism, gss_OID_set * name_types) {
  OM_uint32 major;
  OM_uint32 minor;
  ;
  if ((mechanism != ((gss_OID)0)) && !(((gss_mech_spnego)->length == (mechanism)->length) && (memcmp((gss_mech_spnego)->elements, (mechanism)->elements, (gss_mech_spnego)->length) == 0))) {
    *minor_status = 0;
    return ((((OM_uint32)13UL) << 16));
  }
  major = gss_create_empty_oid_set(minor_status, name_types);
  if (major == 0) {
    if (((major = gss_add_oid_set_member(minor_status, (gss_OID)GSS_C_NT_USER_NAME, name_types)) == 0) && ((major = gss_add_oid_set_member(minor_status, (gss_OID)GSS_C_NT_MACHINE_UID_NAME, name_types)) == 0) && ((major = gss_add_oid_set_member(minor_status, (gss_OID)GSS_C_NT_STRING_UID_NAME, name_types)) == 0)) {
      major = gss_add_oid_set_member(minor_status, (gss_OID)GSS_C_NT_HOSTBASED_SERVICE, name_types);
    }
    if (major != 0)
      (void)gss_release_oid_set(&minor, name_types);
  }
  ;
  return (major);
}

c_fn OM_uint32 spnego_gss_unwrap(OM_uint32 * minor_status, gss_ctx_id_t context_handle, gss_buffer_t input_message_buffer, gss_buffer_t output_message_buffer, int * conf_state, gss_qop_t * qop_state) {
  OM_uint32 ret;
  spnego_gss_ctx_id_t sc = (spnego_gss_ctx_id_t)context_handle;
  if (sc->ctx_handle == ((gss_ctx_id_t)0))
    return ((((OM_uint32)8UL) << 16));
  ret = gss_unwrap(minor_status, sc->ctx_handle, input_message_buffer, output_message_buffer, conf_state, qop_state);
  return (ret);
}

c_fn OM_uint32 spnego_gss_wrap(OM_uint32 * minor_status, gss_ctx_id_t context_handle, int conf_req_flag, gss_qop_t qop_req, gss_buffer_t input_message_buffer, int * conf_state, gss_buffer_t output_message_buffer) {
  OM_uint32 ret;
  spnego_gss_ctx_id_t sc = (spnego_gss_ctx_id_t)context_handle;
  if (sc->ctx_handle == ((gss_ctx_id_t)0))
    return ((((OM_uint32)8UL) << 16));
  ret = gss_wrap(minor_status, sc->ctx_handle, conf_req_flag, qop_req, input_message_buffer, conf_state, output_message_buffer);
  return (ret);
}

c_fn OM_uint32 spnego_gss_process_context_token(OM_uint32 * minor_status, const gss_ctx_id_t context_handle, const gss_buffer_t token_buffer) {
  OM_uint32 ret;
  spnego_gss_ctx_id_t sc = (spnego_gss_ctx_id_t)context_handle;
  if (!sc->opened)
    return ((((OM_uint32)9UL) << 16));
  ret = gss_process_context_token(minor_status, sc->ctx_handle, token_buffer);
  return (ret);
}

c_fn OM_uint32 spnego_gss_delete_sec_context(OM_uint32 * minor_status, gss_ctx_id_t * context_handle, gss_buffer_t output_token) {
  OM_uint32 ret = 0;
  spnego_gss_ctx_id_t * ctx = (spnego_gss_ctx_id_t *)context_handle;
  *minor_status = 0;
  if (context_handle == ((void *)0))
    return ((((OM_uint32)13UL) << 16));
  if (*ctx == ((void *)0))
    return (0);
  (void)gss_delete_sec_context(minor_status, &(*ctx)->ctx_handle, output_token);
  (void)release_spnego_ctx(ctx);
  return (ret);
}

c_fn OM_uint32 spnego_gss_context_time(OM_uint32 * minor_status, const gss_ctx_id_t context_handle, OM_uint32 * time_rec) {
  OM_uint32 ret;
  spnego_gss_ctx_id_t sc = (spnego_gss_ctx_id_t)context_handle;
  if (sc->ctx_handle == ((gss_ctx_id_t)0))
    return ((((OM_uint32)8UL) << 16));
  ret = gss_context_time(minor_status, sc->ctx_handle, time_rec);
  return (ret);
}

c_fn OM_uint32 spnego_gss_export_sec_context(OM_uint32 * minor_status, gss_ctx_id_t * context_handle, gss_buffer_t interprocess_token) {
  OM_uint32 ret;
  spnego_gss_ctx_id_t sc = *(spnego_gss_ctx_id_t *)context_handle;
  if (!sc->opened)
    return (((OM_uint32)16UL) << 16);
  ret = gss_export_sec_context(minor_status, &sc->ctx_handle, interprocess_token);
  if (sc->ctx_handle == ((gss_ctx_id_t)0)) {
    release_spnego_ctx(&sc);
    *context_handle = ((gss_ctx_id_t)0);
  }
  return (ret);
}

c_fn OM_uint32 spnego_gss_import_sec_context(OM_uint32 * minor_status, const gss_buffer_t interprocess_token, gss_ctx_id_t * context_handle) {
  OM_uint32 ret;
  OM_uint32 tmpmin;
  gss_ctx_id_t mctx;
  spnego_gss_ctx_id_t sc;
  int initiate;
  int opened;
  struct k5input in;
  uint32_t oidlen;
  const void * oidbytes;
  gss_OID_desc oid;
  if (interprocess_token == ((gss_buffer_t)0))
    return (((OM_uint32)9UL) << 16);
  k5_input_init(&in, interprocess_token->value, interprocess_token->length);
  oidlen = k5_input_get_uint32_be(&in);
  oidbytes = k5_input_get_bytes(&in, oidlen);
  if (oidbytes == ((void *)0))
    return (((OM_uint32)9UL) << 16);
  oid.length = oidlen;
  oid.elements = (void *)oidbytes;
  if ((((&oid)->length == (gss_mech_spnego)->length) && (memcmp((&oid)->elements, (gss_mech_spnego)->elements, (&oid)->length) == 0)))
    return (((OM_uint32)9UL) << 16);
  ret = gss_import_sec_context(minor_status, interprocess_token, &mctx);
  if (ret != 0)
    return ret;
  ret = gss_inquire_context(&tmpmin, mctx, ((void *)0), ((void *)0), ((void *)0), ((void *)0), ((void *)0), &initiate, &opened);
  if (ret != 0 || !opened) {
    (void)gss_delete_sec_context(&tmpmin, &mctx, ((gss_buffer_t)0));
    return (((OM_uint32)13UL) << 16);
  }
  sc = create_spnego_ctx(initiate);
  if (sc == ((void *)0)) {
    (void)gss_delete_sec_context(&tmpmin, &mctx, ((gss_buffer_t)0));
    return (((OM_uint32)13UL) << 16);
  }
  sc->ctx_handle = mctx;
  sc->opened = 1;
  *context_handle = (gss_ctx_id_t)sc;
  return 0;
}

c_fn OM_uint32 spnego_gss_inquire_context(OM_uint32 * minor_status, const gss_ctx_id_t context_handle, gss_name_t * src_name, gss_name_t * targ_name, OM_uint32 * lifetime_rec, gss_OID * mech_type, OM_uint32 * ctx_flags, int * locally_initiated, int * opened) {
  OM_uint32 ret = 0;
  spnego_gss_ctx_id_t sc = (spnego_gss_ctx_id_t)context_handle;
  if (src_name != ((void *)0))
    *src_name = ((gss_name_t)0);
  if (targ_name != ((void *)0))
    *targ_name = ((gss_name_t)0);
  if (lifetime_rec != ((void *)0))
    *lifetime_rec = 0;
  if (mech_type != ((void *)0))
    *mech_type = (gss_OID)gss_mech_spnego;
  if (ctx_flags != ((void *)0))
    *ctx_flags = 0;
  if (locally_initiated != ((void *)0))
    *locally_initiated = sc->initiate;
  if (opened != ((void *)0))
    *opened = sc->opened;
  if (sc->ctx_handle != ((gss_ctx_id_t)0)) {
    ret = gss_inquire_context(minor_status, sc->ctx_handle, src_name, targ_name, lifetime_rec, mech_type, ctx_flags, ((void *)0), ((void *)0));
  }
  if (!sc->opened) {
    if (mech_type != ((void *)0))
      *mech_type = (gss_OID)gss_mech_spnego;
    if (ctx_flags != ((void *)0)) {
      *ctx_flags &= ~128;
      *ctx_flags &= ~256;
    }
  }
  return (ret);
}

c_fn OM_uint32 spnego_gss_wrap_size_limit(OM_uint32 * minor_status, const gss_ctx_id_t context_handle, int conf_req_flag, gss_qop_t qop_req, OM_uint32 req_output_size, OM_uint32 * max_input_size) {
  OM_uint32 ret;
  spnego_gss_ctx_id_t sc = (spnego_gss_ctx_id_t)context_handle;
  if (sc->ctx_handle == ((gss_ctx_id_t)0))
    return ((((OM_uint32)8UL) << 16));
  ret = gss_wrap_size_limit(minor_status, sc->ctx_handle, conf_req_flag, qop_req, req_output_size, max_input_size);
  return (ret);
}

c_fn OM_uint32 spnego_gss_localname(OM_uint32 * minor_status, const gss_name_t pname, const gss_const_OID mech_type, gss_buffer_t localname) {
  return gss_localname(minor_status, pname, ((gss_OID)0), localname);
}

c_fn OM_uint32 spnego_gss_get_mic(OM_uint32 * minor_status, const gss_ctx_id_t context_handle, gss_qop_t qop_req, const gss_buffer_t message_buffer, gss_buffer_t message_token) {
  OM_uint32 ret;
  spnego_gss_ctx_id_t sc = (spnego_gss_ctx_id_t)context_handle;
  if (sc->ctx_handle == ((gss_ctx_id_t)0))
    return ((((OM_uint32)8UL) << 16));
  ret = gss_get_mic(minor_status, sc->ctx_handle, qop_req, message_buffer, message_token);
  return (ret);
}

c_fn OM_uint32 spnego_gss_verify_mic(OM_uint32 * minor_status, const gss_ctx_id_t context_handle, const gss_buffer_t msg_buffer, const gss_buffer_t token_buffer, gss_qop_t * qop_state) {
  OM_uint32 ret;
  spnego_gss_ctx_id_t sc = (spnego_gss_ctx_id_t)context_handle;
  if (sc->ctx_handle == ((gss_ctx_id_t)0))
    return ((((OM_uint32)8UL) << 16));
  ret = gss_verify_mic(minor_status, sc->ctx_handle, msg_buffer, token_buffer, qop_state);
  return (ret);
}

c_fn OM_uint32 spnego_gss_inquire_sec_context_by_oid(OM_uint32 * minor_status, const gss_ctx_id_t context_handle, const gss_OID desired_object, gss_buffer_set_t * data_set) {
  OM_uint32 ret;
  spnego_gss_ctx_id_t sc = (spnego_gss_ctx_id_t)context_handle;
  if (sc->ctx_handle == ((gss_ctx_id_t)0))
    return ((((OM_uint32)16UL) << 16));
  ret = gss_inquire_sec_context_by_oid(minor_status, sc->ctx_handle, desired_object, data_set);
  return (ret);
}

c_fn OM_uint32 spnego_gss_inquire_cred_by_oid(OM_uint32 * minor_status, const gss_cred_id_t cred_handle, const gss_OID desired_object, gss_buffer_set_t * data_set) {
  OM_uint32 ret;
  spnego_gss_cred_id_t spcred = (spnego_gss_cred_id_t)cred_handle;
  gss_cred_id_t mcred;
  mcred = (spcred == ((void *)0)) ? ((gss_cred_id_t)0) : spcred->mcred;
  ret = gss_inquire_cred_by_oid(minor_status, mcred, desired_object, data_set);
  return (ret);
}

c_global static const gss_OID_desc no_ci_flags_oid[1] = { { 6, __c_bytes "2a85702b0d1d" } };

c_fn OM_uint32 spnego_gss_set_cred_option(OM_uint32 * minor_status, gss_cred_id_t * cred_handle, const gss_OID desired_object, const gss_buffer_t value) {
  OM_uint32 ret;
  OM_uint32 tmp_minor_status;
  spnego_gss_cred_id_t spcred = (spnego_gss_cred_id_t)*cred_handle;
  gss_cred_id_t mcred;
  mcred = (spcred == ((void *)0)) ? ((gss_cred_id_t)0) : spcred->mcred;
  ret = gss_set_cred_option(minor_status, &mcred, desired_object, value);
  if (ret == 0 && spcred == ((void *)0)) {
    ret = create_spnego_cred(minor_status, mcred, &spcred);
    if (ret != 0) {
      gss_release_cred(&tmp_minor_status, &mcred);
      return (ret);
    }
    *cred_handle = (gss_cred_id_t)spcred;
  }
  if (ret != 0)
    return (ret);
  if ((((desired_object)->length == (no_ci_flags_oid)->length) && (memcmp((desired_object)->elements, (no_ci_flags_oid)->elements, (desired_object)->length) == 0)))
    spcred->no_ask_integ = 1;
  return (0);
}

c_fn OM_uint32 spnego_gss_set_sec_context_option(OM_uint32 * minor_status, gss_ctx_id_t * context_handle, const gss_OID desired_object, const gss_buffer_t value) {
  OM_uint32 ret;
  spnego_gss_ctx_id_t sc = (spnego_gss_ctx_id_t)*context_handle;
  if (sc == ((void *)0) || sc->ctx_handle == ((gss_ctx_id_t)0))
    return ((((OM_uint32)16UL) << 16));
  ret = gss_set_sec_context_option(minor_status, &sc->ctx_handle, desired_object, value);
  return (ret);
}

c_fn OM_uint32 spnego_gss_wrap_aead(OM_uint32 * minor_status, gss_ctx_id_t context_handle, int conf_req_flag, gss_qop_t qop_req, gss_buffer_t input_assoc_buffer, gss_buffer_t input_payload_buffer, int * conf_state, gss_buffer_t output_message_buffer) {
  OM_uint32 ret;
  spnego_gss_ctx_id_t sc = (spnego_gss_ctx_id_t)context_handle;
  if (sc->ctx_handle == ((gss_ctx_id_t)0))
    return ((((OM_uint32)8UL) << 16));
  ret = gss_wrap_aead(minor_status, sc->ctx_handle, conf_req_flag, qop_req, input_assoc_buffer, input_payload_buffer, conf_state, output_message_buffer);
  return (ret);
}

c_fn OM_uint32 spnego_gss_unwrap_aead(OM_uint32 * minor_status, gss_ctx_id_t context_handle, gss_buffer_t input_message_buffer, gss_buffer_t input_assoc_buffer, gss_buffer_t output_payload_buffer, int * conf_state, gss_qop_t * qop_state) {
  OM_uint32 ret;
  spnego_gss_ctx_id_t sc = (spnego_gss_ctx_id_t)context_handle;
  if (sc->ctx_handle == ((gss_ctx_id_t)0))
    return ((((OM_uint32)8UL) << 16));
  ret = gss_unwrap_aead(minor_status, sc->ctx_handle, input_message_buffer, input_assoc_buffer, output_payload_buffer, conf_state, qop_state);
  return (ret);
}

c_fn OM_uint32 spnego_gss_wrap_iov(OM_uint32 * minor_status, gss_ctx_id_t context_handle, int conf_req_flag, gss_qop_t qop_req, int * conf_state, gss_iov_buffer_desc * iov, int iov_count) {
  OM_uint32 ret;
  spnego_gss_ctx_id_t sc = (spnego_gss_ctx_id_t)context_handle;
  if (sc->ctx_handle == ((gss_ctx_id_t)0))
    return ((((OM_uint32)8UL) << 16));
  ret = gss_wrap_iov(minor_status, sc->ctx_handle, conf_req_flag, qop_req, conf_state, iov, iov_count);
  return (ret);
}

c_fn OM_uint32 spnego_gss_unwrap_iov(OM_uint32 * minor_status, gss_ctx_id_t context_handle, int * conf_state, gss_qop_t * qop_state, gss_iov_buffer_desc * iov, int iov_count) {
  OM_uint32 ret;
  spnego_gss_ctx_id_t sc = (spnego_gss_ctx_id_t)context_handle;
  if (sc->ctx_handle == ((gss_ctx_id_t)0))
    return ((((OM_uint32)8UL) << 16));
  ret = gss_unwrap_iov(minor_status, sc->ctx_handle, conf_state, qop_state, iov, iov_count);
  return (ret);
}

c_fn OM_uint32 spnego_gss_wrap_iov_length(OM_uint32 * minor_status, gss_ctx_id_t context_handle, int conf_req_flag, gss_qop_t qop_req, int * conf_state, gss_iov_buffer_desc * iov, int iov_count) {
  OM_uint32 ret;
  spnego_gss_ctx_id_t sc = (spnego_gss_ctx_id_t)context_handle;
  if (sc->ctx_handle == ((gss_ctx_id_t)0))
    return ((((OM_uint32)8UL) << 16));
  ret = gss_wrap_iov_length(minor_status, sc->ctx_handle, conf_req_flag, qop_req, conf_state, iov, iov_count);
  return (ret);
}

c_fn OM_uint32 spnego_gss_complete_auth_token(OM_uint32 * minor_status, const gss_ctx_id_t context_handle, gss_buffer_t input_message_buffer) {
  OM_uint32 ret;
  spnego_gss_ctx_id_t sc = (spnego_gss_ctx_id_t)context_handle;
  if (sc->ctx_handle == ((gss_ctx_id_t)0))
    return ((((OM_uint32)16UL) << 16));
  ret = gss_complete_auth_token(minor_status, sc->ctx_handle, input_message_buffer);
  return (ret);
}

c_fn OM_uint32 spnego_gss_acquire_cred_impersonate_name(OM_uint32 * minor_status, const gss_cred_id_t impersonator_cred_handle, const gss_name_t desired_name, OM_uint32 time_req, gss_OID_set desired_mechs, gss_cred_usage_t cred_usage, gss_cred_id_t * output_cred_handle, gss_OID_set * actual_mechs, OM_uint32 * time_rec) {
  OM_uint32 status;
  OM_uint32 tmpmin;
  gss_OID_set amechs = ((gss_OID_set)0);
  spnego_gss_cred_id_t imp_spcred = ((void *)0);
  spnego_gss_cred_id_t out_spcred = ((void *)0);
  gss_cred_id_t imp_mcred;
  gss_cred_id_t out_mcred = ((gss_cred_id_t)0);
  ;
  if (actual_mechs)
    *actual_mechs = ((void *)0);
  if (time_rec)
    *time_rec = 0;
  imp_spcred = (spnego_gss_cred_id_t)impersonator_cred_handle;
  imp_mcred = imp_spcred ? imp_spcred->mcred : ((gss_cred_id_t)0);
  status = gss_inquire_cred(minor_status, imp_mcred, ((void *)0), ((void *)0), ((void *)0), &amechs);
  if (status != 0)
    return status;
  status = gss_acquire_cred_impersonate_name(minor_status, imp_mcred, desired_name, time_req, amechs, cred_usage, &out_mcred, actual_mechs, time_rec);
  if (status != 0)
    goto cleanup;
  status = create_spnego_cred(minor_status, out_mcred, &out_spcred);
  if (status != 0)
    goto cleanup;
  out_mcred = ((gss_cred_id_t)0);
  *output_cred_handle = (gss_cred_id_t)out_spcred;
  cleanup:
  (void)gss_release_oid_set(&tmpmin, &amechs);
  (void)gss_release_cred(&tmpmin, &out_mcred);
  ;
  return (status);
}

c_fn OM_uint32 spnego_gss_acquire_cred_with_password(OM_uint32 * minor_status, const gss_name_t desired_name, const gss_buffer_t password, OM_uint32 time_req, const gss_OID_set desired_mechs, gss_cred_usage_t cred_usage, gss_cred_id_t * output_cred_handle, gss_OID_set * actual_mechs, OM_uint32 * time_rec) {
  OM_uint32 status;
  OM_uint32 tmpmin;
  gss_OID_set amechs = ((gss_OID_set)0);
  gss_cred_id_t mcred = ((void *)0);
  spnego_gss_cred_id_t spcred = ((void *)0);
  ;
  if (actual_mechs)
    *actual_mechs = ((void *)0);
  if (time_rec)
    *time_rec = 0;
  status = get_available_mechs(minor_status, desired_name, cred_usage, ((gss_const_key_value_set_t)0), ((void *)0), &amechs, ((void *)0));
  if (status != 0)
    goto cleanup;
  status = gss_acquire_cred_with_password(minor_status, desired_name, password, time_req, amechs, cred_usage, &mcred, actual_mechs, time_rec);
  if (status != 0)
    goto cleanup;
  status = create_spnego_cred(minor_status, mcred, &spcred);
  if (status != 0)
    goto cleanup;
  mcred = ((gss_cred_id_t)0);
  *output_cred_handle = (gss_cred_id_t)spcred;
  cleanup:
  (void)gss_release_oid_set(&tmpmin, &amechs);
  (void)gss_release_cred(&tmpmin, &mcred);
  ;
  return (status);
}

c_fn OM_uint32 spnego_gss_display_name_ext(OM_uint32 * minor_status, gss_name_t name, gss_OID display_as_name_type, gss_buffer_t display_name) {
  OM_uint32 ret;
  ret = gss_display_name_ext(minor_status, name, display_as_name_type, display_name);
  return (ret);
}

c_fn OM_uint32 spnego_gss_inquire_name(OM_uint32 * minor_status, gss_name_t name, int * name_is_MN, gss_OID * MN_mech, gss_buffer_set_t * attrs) {
  OM_uint32 ret;
  ret = gss_inquire_name(minor_status, name, name_is_MN, MN_mech, attrs);
  return (ret);
}

c_fn OM_uint32 spnego_gss_get_name_attribute(OM_uint32 * minor_status, gss_name_t name, gss_buffer_t attr, int * authenticated, int * complete, gss_buffer_t value, gss_buffer_t display_value, int * more) {
  OM_uint32 ret;
  ret = gss_get_name_attribute(minor_status, name, attr, authenticated, complete, value, display_value, more);
  return (ret);
}

c_fn OM_uint32 spnego_gss_set_name_attribute(OM_uint32 * minor_status, gss_name_t name, int complete, gss_buffer_t attr, gss_buffer_t value) {
  OM_uint32 ret;
  ret = gss_set_name_attribute(minor_status, name, complete, attr, value);
  return (ret);
}

c_fn OM_uint32 spnego_gss_delete_name_attribute(OM_uint32 * minor_status, gss_name_t name, gss_buffer_t attr) {
  OM_uint32 ret;
  ret = gss_delete_name_attribute(minor_status, name, attr);
  return (ret);
}

c_fn OM_uint32 spnego_gss_export_name_composite(OM_uint32 * minor_status, gss_name_t name, gss_buffer_t exp_composite_name) {
  OM_uint32 ret;
  ret = gss_export_name_composite(minor_status, name, exp_composite_name);
  return (ret);
}

c_fn OM_uint32 spnego_gss_map_name_to_any(OM_uint32 * minor_status, gss_name_t name, int authenticated, gss_buffer_t type_id, gss_any_t * output) {
  OM_uint32 ret;
  ret = gss_map_name_to_any(minor_status, name, authenticated, type_id, output);
  return (ret);
}

c_fn OM_uint32 spnego_gss_release_any_name_mapping(OM_uint32 * minor_status, gss_name_t name, gss_buffer_t type_id, gss_any_t * input) {
  OM_uint32 ret;
  ret = gss_release_any_name_mapping(minor_status, name, type_id, input);
  return (ret);
}

c_fn OM_uint32 spnego_gss_pseudo_random(OM_uint32 * minor_status, gss_ctx_id_t context, int prf_key, const gss_buffer_t prf_in, ssize_t desired_output_len, gss_buffer_t prf_out) {
  OM_uint32 ret;
  spnego_gss_ctx_id_t sc = (spnego_gss_ctx_id_t)context;
  if (sc->ctx_handle == ((gss_ctx_id_t)0))
    return ((((OM_uint32)8UL) << 16));
  ret = gss_pseudo_random(minor_status, sc->ctx_handle, prf_key, prf_in, desired_output_len, prf_out);
  return (ret);
}

c_fn OM_uint32 spnego_gss_set_neg_mechs(OM_uint32 * minor_status, gss_cred_id_t cred_handle, const gss_OID_set mech_list) {
  OM_uint32 ret;
  spnego_gss_cred_id_t spcred = (spnego_gss_cred_id_t)cred_handle;
  gss_release_oid_set(minor_status, &spcred->neg_mechs);
  ret = generic_gss_copy_oid_set(minor_status, mech_list, &spcred->neg_mechs);
  if (ret == 0) {
    (void)gss_set_neg_mechs(minor_status, spcred->mcred, spcred->neg_mechs);
  }
  return (ret);
}

c_fn OM_uint32 spnego_gss_inquire_mech_for_saslname(OM_uint32 * minor_status, const gss_buffer_t sasl_mech_name, gss_OID * mech_type) {
  if (sasl_mech_name->length == ((sizeof(("SPNEGO"))) - 1) && memcmp(sasl_mech_name->value, "SPNEGO", ((sizeof(("SPNEGO"))) - 1)) == 0) {
    if (mech_type != ((void *)0))
      *mech_type = (gss_OID)gss_mech_spnego;
    return (0);
  }
  return ((((OM_uint32)1UL) << 16));
}

c_fn OM_uint32 spnego_gss_inquire_saslname_for_mech(OM_uint32 * minor_status, const gss_OID desired_mech, gss_buffer_t sasl_mech_name, gss_buffer_t mech_name, gss_buffer_t mech_description) {
  *minor_status = 0;
  if (!(((desired_mech)->length == (gss_mech_spnego)->length) && (memcmp((desired_mech)->elements, (gss_mech_spnego)->elements, (desired_mech)->length) == 0)))
    return ((((OM_uint32)1UL) << 16));
  if (!gssint_g_make_string_buffer("SPNEGO", sasl_mech_name) || !gssint_g_make_string_buffer("spnego", mech_name) || !gssint_g_make_string_buffer("Simple and Protected GSS-API Negotiation Mechanism", mech_description))
    goto fail;
  return (0);
  fail:
  *minor_status = 12;
  return ((((OM_uint32)13UL) << 16));
}

c_fn OM_uint32 spnego_gss_inquire_attrs_for_mech(OM_uint32 * minor_status, gss_const_OID mech, gss_OID_set * mech_attrs, gss_OID_set * known_mech_attrs) {
  OM_uint32 major;
  OM_uint32 tmpMinor;
  *minor_status = 0;
  if (mech_attrs == ((void *)0))
    return (0);
  major = gss_create_empty_oid_set(minor_status, mech_attrs);
  if (((major) & ((((OM_uint32)255UL) << 24) | (((OM_uint32)255UL) << 16))))
    goto cleanup;
  do {
    major = gss_add_oid_set_member(minor_status, (gss_OID)GSS_C_MA_MECH_NEGO, mech_attrs);
    if (((major) & ((((OM_uint32)255UL) << 24) | (((OM_uint32)255UL) << 16))))
      goto cleanup;
  } while (0);
  do {
    major = gss_add_oid_set_member(minor_status, (gss_OID)GSS_C_MA_ITOK_FRAMED, mech_attrs);
    if (((major) & ((((OM_uint32)255UL) << 24) | (((OM_uint32)255UL) << 16))))
      goto cleanup;
  } while (0);
  cleanup:
  if (((major) & ((((OM_uint32)255UL) << 24) | (((OM_uint32)255UL) << 16))))
    gss_release_oid_set(&tmpMinor, mech_attrs);
  return (major);
}

c_fn OM_uint32 spnego_gss_export_cred(OM_uint32 * minor_status, gss_cred_id_t cred_handle, gss_buffer_t token) {
  spnego_gss_cred_id_t spcred = (spnego_gss_cred_id_t)cred_handle;
  return (gss_export_cred(minor_status, spcred->mcred, token));
}

c_fn OM_uint32 spnego_gss_import_cred(OM_uint32 * minor_status, gss_buffer_t token, gss_cred_id_t * cred_handle) {
  OM_uint32 ret;
  OM_uint32 tmpmin;
  spnego_gss_cred_id_t spcred;
  gss_cred_id_t mcred;
  struct k5input in;
  uint32_t oidlen;
  uint32_t toklen;
  const void * oidbytes;
  gss_OID_desc oid;
  if (token == ((gss_buffer_t)0))
    return (((OM_uint32)9UL) << 16);
  k5_input_init(&in, token->value, token->length);
  while (in.len > 0) {
    oidlen = k5_input_get_uint32_be(&in);
    oidbytes = k5_input_get_bytes(&in, oidlen);
    toklen = k5_input_get_uint32_be(&in);
    if (oidbytes == ((void *)0) || k5_input_get_bytes(&in, toklen) == ((void *)0))
      return (((OM_uint32)9UL) << 16);
    oid.length = oidlen;
    oid.elements = (void *)oidbytes;
    if ((((&oid)->length == (gss_mech_spnego)->length) && (memcmp((&oid)->elements, (gss_mech_spnego)->elements, (&oid)->length) == 0)))
      return (((OM_uint32)9UL) << 16);
  }
  ret = gss_import_cred(minor_status, token, &mcred);
  if (((ret) & ((((OM_uint32)255UL) << 24) | (((OM_uint32)255UL) << 16))))
    return (ret);
  ret = create_spnego_cred(minor_status, mcred, &spcred);
  if (((ret) & ((((OM_uint32)255UL) << 24) | (((OM_uint32)255UL) << 16)))) {
    (void)gss_release_cred(&tmpmin, &mcred);
    return (ret);
  }
  *cred_handle = (gss_cred_id_t)spcred;
  return (ret);
}

c_fn OM_uint32 spnego_gss_get_mic_iov(OM_uint32 * minor_status, gss_ctx_id_t context_handle, gss_qop_t qop_req, gss_iov_buffer_desc * iov, int iov_count) {
  spnego_gss_ctx_id_t sc = (spnego_gss_ctx_id_t)context_handle;
  if (sc->ctx_handle == ((gss_ctx_id_t)0))
    return ((((OM_uint32)8UL) << 16));
  return gss_get_mic_iov(minor_status, sc->ctx_handle, qop_req, iov, iov_count);
}

c_fn OM_uint32 spnego_gss_verify_mic_iov(OM_uint32 * minor_status, gss_ctx_id_t context_handle, gss_qop_t * qop_state, gss_iov_buffer_desc * iov, int iov_count) {
  spnego_gss_ctx_id_t sc = (spnego_gss_ctx_id_t)context_handle;
  if (sc->ctx_handle == ((gss_ctx_id_t)0))
    return ((((OM_uint32)8UL) << 16));
  return gss_verify_mic_iov(minor_status, sc->ctx_handle, qop_state, iov, iov_count);
}

c_fn OM_uint32 spnego_gss_get_mic_iov_length(OM_uint32 * minor_status, gss_ctx_id_t context_handle, gss_qop_t qop_req, gss_iov_buffer_desc * iov, int iov_count) {
  spnego_gss_ctx_id_t sc = (spnego_gss_ctx_id_t)context_handle;
  if (sc->ctx_handle == ((gss_ctx_id_t)0))
    return ((((OM_uint32)8UL) << 16));
  return gss_get_mic_iov_length(minor_status, sc->ctx_handle, qop_req, iov, iov_count);
}

c_fn static void release_spnego_ctx(spnego_gss_ctx_id_t * ctx) {
  spnego_gss_ctx_id_t context;
  OM_uint32 minor_stat;
  context = *ctx;
  if (context != ((void *)0)) {
    (void)gss_release_buffer(&minor_stat, &context->DER_mechTypes);
    (void)gss_release_oid_set(&minor_stat, &context->mech_set);
    (void)gss_release_name(&minor_stat, &context->internal_name);
    (void)gss_release_cred(&minor_stat, &context->deleg_cred);
    negoex_release_context(context);
    free(context);
    *ctx = ((void *)0);
  }
}

c_fn static OM_uint32 get_available_mechs(OM_uint32 * minor_status, gss_name_t name, gss_cred_usage_t usage, gss_const_key_value_set_t cred_store, gss_cred_id_t * creds, gss_OID_set * rmechs, OM_uint32 * time_rec) {
  OM_uint32 major_status = 0;
  OM_uint32 tmpmin;
  gss_OID_set mechs;
  gss_OID_set goodmechs;
  gss_OID_set_desc except_attrs;
  gss_OID_desc attr_oids[3];
  *rmechs = ((gss_OID_set)0);
  attr_oids[0] = *GSS_C_MA_DEPRECATED;
  attr_oids[1] = *GSS_C_MA_NOT_DFLT_MECH;
  attr_oids[2] = *GSS_C_MA_MECH_NEGO;
  except_attrs.count = (sizeof((attr_oids))) / (sizeof((attr_oids[0])));
  except_attrs.elements = attr_oids;
  major_status = gss_indicate_mechs_by_attrs(minor_status, ((gss_OID_set)0), &except_attrs, ((gss_OID_set)0), &mechs);
  if (mechs->count > 0 && major_status == 0 && creds != ((void *)0)) {
    major_status = gss_acquire_cred_from(minor_status, name, ((OM_uint32)4294967295UL), mechs, usage, cred_store, creds, &goodmechs, time_rec);
    if (major_status == 0) {
      (void)gss_release_oid_set(&tmpmin, &mechs);
      mechs = goodmechs;
    }
  }
  if (mechs->count > 0 && major_status == 0) {
    *rmechs = mechs;
  } else {
    (void)gss_release_oid_set(&tmpmin, &mechs);
    *minor_status = 536870913;
    (*(minor_status) = gssint_mecherrmap_map_errcode(*(minor_status)));
    if (major_status == 0)
      major_status = (((OM_uint32)13UL) << 16);
  }
  return (major_status);
}

c_fn static int negoex_and_spnego(gss_OID mech) {
  OM_uint32 ret;
  OM_uint32 minor;
  gss_OID_set attrs;
  int present;
  ret = gss_inquire_attrs_for_mech(&minor, mech, &attrs, ((void *)0));
  if (ret != 0 || attrs == ((gss_OID_set)0))
    return 0;
  (void)generic_gss_test_oid_set_member(&minor, GSS_C_MA_NEGOEX_AND_SPNEGO, attrs, &present);
  (void)gss_release_oid_set(&minor, &attrs);
  return present;
}

c_fn static OM_uint32 get_negotiable_mechs(OM_uint32 * minor_status, spnego_gss_ctx_id_t sc, spnego_gss_cred_id_t spcred, gss_cred_usage_t usage) {
  OM_uint32 ret;
  OM_uint32 tmpmin;
  gss_cred_id_t creds = ((gss_cred_id_t)0);
  gss_OID_set cred_mechs = ((gss_OID_set)0);
  gss_OID_set mechs;
  unsigned int i;
  int present;
  int added_negoex = 0;
  auth_scheme scheme;
  if (spcred != ((void *)0)) {
    ret = gss_inquire_cred(minor_status, spcred->mcred, ((void *)0), ((void *)0), ((void *)0), &cred_mechs);
    if (ret != 0)
      return (ret);
  } else {
    ret = get_available_mechs(minor_status, ((gss_name_t)0), usage, ((gss_const_key_value_set_t)0), &creds, &cred_mechs, ((void *)0));
    if (ret != 0)
      return (ret);
    gss_release_cred(&tmpmin, &creds);
  }
  mechs = (spcred != ((void *)0) && spcred->neg_mechs != ((gss_OID_set)0)) ? spcred->neg_mechs : cred_mechs;
  ret = gss_create_empty_oid_set(minor_status, &sc->mech_set);
  if (ret != 0)
    goto cleanup;
  for (i = 0; i < mechs->count; i++) {
    if (mechs != cred_mechs) {
      gss_test_oid_set_member(&tmpmin, &mechs->elements[i], cred_mechs, &present);
      if (!present)
        continue;
    }
    ret = gssspi_query_mechanism_info(&tmpmin, &mechs->elements[i], scheme);
    if (ret == 0) {
      ret = negoex_add_auth_mech(minor_status, sc, &mechs->elements[i], scheme);
      if (ret != 0)
        goto cleanup;
      if (!added_negoex) {
        ret = gss_add_oid_set_member(minor_status, &negoex_mech, &sc->mech_set);
        if (ret != 0)
          goto cleanup;
        added_negoex = 1;
      }
      if (!negoex_and_spnego(&mechs->elements[i]))
        continue;
    }
    ret = gss_add_oid_set_member(minor_status, &mechs->elements[i], &sc->mech_set);
    if (ret != 0)
      goto cleanup;
  }
  *minor_status = 0;
  cleanup:
  if (ret != 0 || sc->mech_set->count == 0) {
    *minor_status = 536870913;
    (*(minor_status) = gssint_mecherrmap_map_errcode(*(minor_status)));
    ret = (((OM_uint32)13UL) << 16);
  }
  gss_release_oid_set(&tmpmin, &cred_mechs);
  return (ret);
}

c_fn static gss_OID get_mech_oid(OM_uint32 * minor_status, struct k5input * in) {
  struct k5input oidrep;
  OM_uint32 status;
  gss_OID_desc oid;
  gss_OID mech_out = ((void *)0);
  if (!k5_der_get_value(in, 6, &oidrep))
    return (((void *)0));
  oid.length = oidrep.len;
  oid.elements = (uint8_t *)oidrep.ptr;
  status = generic_gss_copy_oid(minor_status, &oid, &mech_out);
  if (status != 0) {
    (*(minor_status) = gssint_mecherrmap_map_errcode(*(minor_status)));
    mech_out = ((void *)0);
  }
  return (mech_out);
}

c_fn static gss_buffer_t get_octet_string(struct k5input * in) {
  gss_buffer_t input_token;
  struct k5input ostr;
  if (!k5_der_get_value(in, 4, &ostr))
    return (((void *)0));
  input_token = (gss_buffer_t)malloc((sizeof(gss_buffer_desc)));
  if (input_token == ((void *)0))
    return (((void *)0));
  input_token->length = ostr.len;
  if (input_token->length > 0) {
    input_token->value = gssalloc_malloc(input_token->length);
    if (input_token->value == ((void *)0)) {
      free(input_token);
      return (((void *)0));
    }
    memcpy(input_token->value, ostr.ptr, input_token->length);
  } else {
    input_token->value = ((void *)0);
  }
  return (input_token);
}

c_fn static gss_OID_set get_mech_set(OM_uint32 * minor_status, struct k5input * in) {
  gss_OID_set returned_mechSet;
  OM_uint32 major_status;
  OM_uint32 tmpmin;
  struct k5input seq;
  if (!k5_der_get_value(in, 48, &seq))
    return (((void *)0));
  major_status = gss_create_empty_oid_set(minor_status, &returned_mechSet);
  if (major_status != 0)
    return (((void *)0));
  while (!seq.status && seq.len > 0) {
    gss_OID_desc * oid = get_mech_oid(minor_status, &seq);
    if (oid == ((void *)0)) {
      gss_release_oid_set(&tmpmin, &returned_mechSet);
      return (((void *)0));
    }
    major_status = gss_add_oid_set_member(minor_status, oid, &returned_mechSet);
    generic_gss_release_oid(minor_status, &oid);
    if (major_status != 0) {
      gss_release_oid_set(&tmpmin, &returned_mechSet);
      return (((void *)0));
    }
  }
  return (returned_mechSet);
}

c_fn static int put_mech_set(gss_OID_set mechSet, gss_buffer_t buffer_out) {
  uint8_t * ptr;
  size_t ilen;
  size_t tlen;
  size_t i;
  struct k5buf buf;
  ilen = 0;
  for (i = 0; i < mechSet->count; i++)
    ilen += k5_der_value_len(mechSet->elements[i].length);
  tlen = k5_der_value_len(ilen);
  ptr = gssalloc_malloc(tlen);
  if (ptr == ((void *)0))
    return -1;
  k5_buf_init_fixed(&buf, ptr, tlen);
  k5_der_add_taglen(&buf, 48, ilen);
  for (i = 0; i < mechSet->count; i++) {
    k5_der_add_value(&buf, 6, mechSet->elements[i].elements, mechSet->elements[i].length);
  }
  ((void)(sizeof((__assert_single_arg(buf.len == tlen)))), __c_stmt_expr({ if (buf.len == tlen) { } else __assert_fail("buf.len == tlen", "spnego_mech.c", 3432, __PRETTY_FUNCTION__); }));
  buffer_out->value = ptr;
  buffer_out->length = tlen;
  return 0;
}

c_fn static OM_uint32 get_req_flags(struct k5input * in, OM_uint32 * req_flags) {
  if (in->status || in->len != 4 || k5_input_get_byte(in) != 3 || k5_input_get_byte(in) != 2 || k5_input_get_byte(in) != 1)
    return (((OM_uint32)9UL) << 16);
  *req_flags = k5_input_get_byte(in) >> 1;
  return 0;
}

c_fn static OM_uint32 get_negTokenInit(OM_uint32 * minor_status, gss_buffer_t buf, gss_buffer_t der_mechSet, gss_OID_set * mechSet, OM_uint32 * req_flags, gss_buffer_t * mechtok, gss_buffer_t * mechListMIC) {
  OM_uint32 err;
  struct k5input in;
  struct k5input seq;
  struct k5input field;
  *minor_status = 0;
  der_mechSet->length = 0;
  der_mechSet->value = ((void *)0);
  *mechSet = ((gss_OID_set)0);
  *req_flags = 0;
  *mechtok = *mechListMIC = ((gss_buffer_t)0);
  k5_input_init(&in, buf->value, buf->length);
  err = verify_token_header(&in, gss_mech_spnego);
  if (err)
    return (((OM_uint32)9UL) << 16);
  if (!k5_der_get_value(&in, 160, &seq))
    return (((OM_uint32)9UL) << 16);
  if (!k5_der_get_value(&seq, 48, &seq))
    return (((OM_uint32)9UL) << 16);
  if (!k5_der_get_value(&seq, 160, &field) || field.len == 0)
    return (((OM_uint32)9UL) << 16);
  der_mechSet->value = gssalloc_malloc(field.len);
  if (der_mechSet->value == ((void *)0))
    return (((OM_uint32)13UL) << 16);
  memcpy(der_mechSet->value, field.ptr, field.len);
  der_mechSet->length = field.len;
  *mechSet = get_mech_set(minor_status, &field);
  if (*mechSet == ((void *)0))
    return (((OM_uint32)13UL) << 16);
  if (k5_der_get_value(&seq, 160 | 1, &field)) {
    err = get_req_flags(&field, req_flags);
    if (err != 0)
      return err;
  }
  if (k5_der_get_value(&seq, 160 | 2, &field)) {
    *mechtok = get_octet_string(&field);
    if (*mechtok == ((gss_buffer_t)0))
      return (((OM_uint32)13UL) << 16);
  }
  if (k5_der_get_value(&seq, 160 | 3, &field)) {
    *mechListMIC = get_octet_string(&field);
    if (*mechListMIC == ((gss_buffer_t)0))
      return (((OM_uint32)13UL) << 16);
  }
  return seq.status ? (((OM_uint32)9UL) << 16) : 0;
}

c_fn static OM_uint32 get_negTokenResp(OM_uint32 * minor_status, struct k5input * in, OM_uint32 * negState, gss_OID * supportedMech, gss_buffer_t * responseToken, gss_buffer_t * mechListMIC) {
  struct k5input seq;
  struct k5input field;
  struct k5input en;
  *negState = 4294967295UL;
  *supportedMech = ((gss_OID)0);
  *responseToken = *mechListMIC = ((gss_buffer_t)0);
  if (!k5_der_get_value(in, 160 | 1, &seq))
    return (((OM_uint32)9UL) << 16);
  (void)k5_der_get_value(&seq, 48, &seq);
  if (k5_der_get_value(&seq, 160, &field)) {
    if (!k5_der_get_value(&field, 10, &en))
      return (((OM_uint32)9UL) << 16);
    if (en.len != 1)
      return (((OM_uint32)9UL) << 16);
    *negState = *en.ptr;
  }
  if (k5_der_get_value(&seq, 160 | 1, &field)) {
    *supportedMech = get_mech_oid(minor_status, &field);
    if (*supportedMech == ((gss_OID)0))
      return (((OM_uint32)9UL) << 16);
  }
  if (k5_der_get_value(&seq, 160 | 2, &field)) {
    *responseToken = get_octet_string(&field);
    if (*responseToken == ((gss_buffer_t)0))
      return (((OM_uint32)9UL) << 16);
  }
  if (k5_der_get_value(&seq, 160 | 3, &field)) {
    *mechListMIC = get_octet_string(&field);
    if (*mechListMIC == ((gss_buffer_t)0))
      return (((OM_uint32)9UL) << 16);
    if (*responseToken && ((*responseToken)->length == (*mechListMIC)->length) && !memcmp((*responseToken)->value, (*mechListMIC)->value, (*responseToken)->length)) {
      OM_uint32 tmpmin;
      gss_release_buffer(&tmpmin, *mechListMIC);
      free(*mechListMIC);
      *mechListMIC = ((void *)0);
    }
  }
  return seq.status ? (((OM_uint32)9UL) << 16) : 0;
}

c_fn static gss_OID negotiate_mech(spnego_gss_ctx_id_t ctx, gss_OID_set received, OM_uint32 * negResult) {
  size_t i;
  size_t j;
  int wrong_krb5_oid;
  for (i = 0; i < received->count; i++) {
    gss_OID mech_oid = &received->elements[i];
    wrong_krb5_oid = 0;
    if ((((mech_oid)->length == (&gss_mech_krb5_wrong_oid)->length) && (memcmp((mech_oid)->elements, (&gss_mech_krb5_wrong_oid)->elements, (mech_oid)->length) == 0))) {
      mech_oid = (gss_OID)&gss_mech_krb5_oid;
      wrong_krb5_oid = 1;
    }
    for (j = 0; j < ctx->mech_set->count; j++) {
      if ((((mech_oid)->length == (&ctx->mech_set->elements[j])->length) && (memcmp((mech_oid)->elements, (&ctx->mech_set->elements[j])->elements, (mech_oid)->length) == 0))) {
        *negResult = (i == 0) ? 1 : 3;
        return wrong_krb5_oid ? (gss_OID)&gss_mech_krb5_wrong_oid : &ctx->mech_set->elements[j];
      }
    }
  }
  *negResult = 2;
  return (((void *)0));
}

c_fn static spnego_token_t make_spnego_token(const char * name) {
  return (spnego_token_t)gssalloc_strdup(name);
}

c_fn static gss_buffer_desc make_err_msg(const char * name) {
  gss_buffer_desc buffer;
  if (name == ((void *)0)) {
    buffer.length = 0;
    buffer.value = ((void *)0);
  } else {
    buffer.length = strlen(name) + 1;
    buffer.value = make_spnego_token(name);
  }
  return (buffer);
}

c_fn static int make_spnego_tokenInit_msg(spnego_gss_ctx_id_t spnego_ctx, int negHintsCompat, gss_buffer_t mic, OM_uint32 req_flags, gss_buffer_t token, send_token_flag sendtoken, gss_buffer_t outbuf) {
  size_t f0len;
  size_t f2len;
  size_t f3len;
  size_t fields_len;
  size_t seq_len;
  size_t choice_len;
  size_t mech_len;
  size_t framed_len;
  uint8_t * t;
  struct k5buf buf;
  if (outbuf == ((gss_buffer_t)0))
    return (-1);
  outbuf->length = 0;
  outbuf->value = ((void *)0);
  fields_len = 0;
  f0len = spnego_ctx->DER_mechTypes.length;
  fields_len += k5_der_value_len(f0len);
  if (token != ((void *)0)) {
    f2len = k5_der_value_len(token->length);
    fields_len += k5_der_value_len(f2len);
  }
  if (mic != ((gss_buffer_t)0)) {
    f3len = k5_der_value_len(mic->length);
    fields_len += k5_der_value_len(f3len);
  }
  seq_len = k5_der_value_len(fields_len);
  choice_len = k5_der_value_len(seq_len);
  mech_len = k5_der_value_len(gss_mech_spnego->length);
  framed_len = k5_der_value_len(mech_len + choice_len);
  t = gssalloc_malloc(framed_len);
  if (t == ((void *)0))
    return (-1);
  k5_buf_init_fixed(&buf, t, framed_len);
  k5_der_add_taglen(&buf, 96, mech_len + choice_len);
  k5_der_add_value(&buf, 6, gss_mech_spnego->elements, gss_mech_spnego->length);
  k5_der_add_taglen(&buf, 160 | 0, seq_len);
  k5_der_add_taglen(&buf, 48, fields_len);
  k5_der_add_value(&buf, 160 | 0, spnego_ctx->DER_mechTypes.value, spnego_ctx->DER_mechTypes.length);
  if (token != ((void *)0)) {
    k5_der_add_taglen(&buf, 160 | 2, f2len);
    k5_der_add_value(&buf, 4, token->value, token->length);
  }
  if (mic != ((gss_buffer_t)0)) {
    uint8_t id = negHintsCompat ? 48 : 4;
    k5_der_add_taglen(&buf, 160 | 3, f3len);
    k5_der_add_value(&buf, id, mic->value, mic->length);
  }
  ((void)(sizeof((__assert_single_arg(buf.len == framed_len)))), __c_stmt_expr({ if (buf.len == framed_len) { } else __assert_fail("buf.len == framed_len", "spnego_mech.c", 3739, __PRETTY_FUNCTION__); }));
  outbuf->length = framed_len;
  outbuf->value = t;
  return (0);
}

c_fn static int make_spnego_tokenTarg_msg(uint8_t status, gss_OID mech_wanted, gss_buffer_t token, gss_buffer_t mic, send_token_flag sendtoken, gss_buffer_t outbuf) {
  size_t f0len;
  size_t f1len;
  size_t f2len;
  size_t f3len;
  size_t fields_len;
  size_t seq_len;
  size_t choice_len;
  uint8_t * t;
  struct k5buf buf;
  if (outbuf == ((gss_buffer_t)0))
    return (-1);
  if (sendtoken == INIT_TOKEN_SEND && mech_wanted == ((gss_OID)0))
    return (-1);
  outbuf->length = 0;
  outbuf->value = ((void *)0);
  fields_len = 0;
  f0len = k5_der_value_len(1);
  fields_len += k5_der_value_len(f0len);
  if (sendtoken == INIT_TOKEN_SEND) {
    f1len = k5_der_value_len(mech_wanted->length);
    fields_len += k5_der_value_len(f1len);
  }
  if (token != ((void *)0) && token->length > 0) {
    f2len = k5_der_value_len(token->length);
    fields_len += k5_der_value_len(f2len);
  }
  if (mic != ((void *)0)) {
    f3len = k5_der_value_len(mic->length);
    fields_len += k5_der_value_len(f3len);
  }
  seq_len = k5_der_value_len(fields_len);
  choice_len = k5_der_value_len(seq_len);
  t = gssalloc_malloc(choice_len);
  if (t == ((void *)0))
    return (-1);
  k5_buf_init_fixed(&buf, t, choice_len);
  k5_der_add_taglen(&buf, 160 | 1, seq_len);
  k5_der_add_taglen(&buf, 48, fields_len);
  k5_der_add_taglen(&buf, 160 | 0, f0len);
  k5_der_add_value(&buf, 10, &status, 1);
  if (sendtoken == INIT_TOKEN_SEND) {
    k5_der_add_taglen(&buf, 160 | 1, f1len);
    k5_der_add_value(&buf, 6, mech_wanted->elements, mech_wanted->length);
  }
  if (token != ((void *)0) && token->length > 0) {
    k5_der_add_taglen(&buf, 160 | 2, f2len);
    k5_der_add_value(&buf, 4, token->value, token->length);
  }
  if (mic != ((void *)0)) {
    k5_der_add_taglen(&buf, 160 | 3, f3len);
    k5_der_add_value(&buf, 4, mic->value, mic->length);
  }
  ((void)(sizeof((__assert_single_arg(buf.len == choice_len)))), __c_stmt_expr({ if (buf.len == choice_len) { } else __assert_fail("buf.len == choice_len", "spnego_mech.c", 3828, __PRETTY_FUNCTION__); }));
  outbuf->length = choice_len;
  outbuf->value = t;
  return (0);
}

c_fn static int verify_token_header(struct k5input * in, gss_OID_const mech) {
  gss_OID_desc oid;
  struct k5input field;
  if (!k5_der_get_value(in, 96, in))
    return ((-2045022964L));
  if (!k5_der_get_value(in, 6, &field))
    return ((-2045022964L));
  oid.length = field.len;
  oid.elements = (uint8_t *)field.ptr;
  return (((&oid)->length == (mech)->length) && (memcmp((&oid)->elements, (mech)->elements, (&oid)->length) == 0)) ? 0 : (-2045022965L);
}

c_global extern const gss_OID_set_desc *const gss_mech_set_krb5_both;

c_fn static int is_kerb_mech(gss_OID oid) {
  int answer = 0;
  OM_uint32 minor;
  (void)gss_test_oid_set_member(&minor, oid, (gss_OID_set)gss_mech_set_krb5_both, &answer);
  return (answer);
}

c_tu_end sourceTU

end Krb5.LibGssapiSpnego.SpnegoMech
