import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibKadm5Srv.SvrPrincipal

open C99

c_tu_begin sourceTU "src/lib/kadm5/srv/svr_principal.c"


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

c_pp "extern char * strdup(const char *) __attribute__((nothrow, malloc, nonnull(1)));"
c_proto extern char * strdup(const char * __s);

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

c_struct _krb5_keyblock {
  krb5_magic magic;
  krb5_enctype enctype;
  unsigned int length;
  krb5_octet * contents;
};

c_typedef struct _krb5_keyblock krb5_keyblock;

c_proto krb5_error_code krb5_c_enctype_compare(krb5_context context, krb5_enctype e1, krb5_enctype e2, krb5_boolean * similar);

c_struct _krb5_authdata {
  krb5_magic magic;
  krb5_authdatatype ad_type;
  unsigned int length;
  krb5_octet * contents;
};

c_typedef struct _krb5_authdata krb5_authdata;

c_proto krb5_boolean krb5_realm_compare(krb5_context context, krb5_const_principal princ1, krb5_const_principal princ2);

c_proto krb5_boolean krb5_principal_compare(krb5_context context, krb5_const_principal princ1, krb5_const_principal princ2);

c_proto krb5_error_code krb5_copy_principal(krb5_context context, krb5_const_principal inprinc, krb5_principal * outprinc);

c_proto void krb5_free_principal(krb5_context context, krb5_principal val);

c_proto void krb5_free_keyblock_contents(krb5_context context, krb5_keyblock * key);

c_proto krb5_error_code krb5_timeofday(krb5_context context, krb5_timestamp * timeret);

c_typedef krb5_int32 krb5_prompt_type;

c_proto void krb5_clear_error_message(krb5_context ctx);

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

c_typedef int bool_t;

c_struct _krb5_tl_data {
  struct _krb5_tl_data * tl_data_next;
  krb5_int16 tl_data_type;
  krb5_ui_2 tl_data_length;
  krb5_octet * tl_data_contents;
};

c_typedef struct _krb5_tl_data krb5_tl_data;

c_struct krb5_string_attr_st {
  char * key;
  char * value;
};

c_typedef struct krb5_string_attr_st krb5_string_attr;

c_struct _krb5_key_data {
  krb5_int16 key_data_ver;
  krb5_ui_2 key_data_kvno;
  krb5_int16 key_data_type[2];
  krb5_ui_2 key_data_length[2];
  krb5_octet * key_data_contents[2];
};

c_typedef struct _krb5_key_data krb5_key_data;

c_struct _krb5_keysalt {
  krb5_int16 type;
  krb5_data data;
};

c_typedef struct _krb5_keysalt krb5_keysalt;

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

c_struct __krb5_key_salt_tuple {
  krb5_enctype ks_enctype;
  krb5_int32 ks_salttype;
};

c_typedef struct __krb5_key_salt_tuple krb5_key_salt_tuple;

c_proto void krb5_db_free_principal(krb5_context kcontext, krb5_db_entry * entry);

c_proto krb5_error_code krb5_db_rename_principal(krb5_context kcontext, krb5_principal source, krb5_principal target);

c_proto krb5_error_code krb5_db_fetch_mkey_list(krb5_context context, krb5_principal mname, const krb5_keyblock * mkey);

c_proto krb5_error_code krb5_dbe_find_enctype(krb5_context kcontext, krb5_db_entry * dbentp, krb5_int32 ktype, krb5_int32 stype, krb5_int32 kvno, krb5_key_data * * kdatap);

c_proto krb5_error_code krb5_dbe_decrypt_key_data(krb5_context context, const krb5_keyblock * mkey, const krb5_key_data * key_data, krb5_keyblock * dbkey, krb5_keysalt * keysalt);

c_proto krb5_error_code krb5_dbe_encrypt_key_data(krb5_context context, const krb5_keyblock * mkey, const krb5_keyblock * dbkey, const krb5_keysalt * keysalt, int keyver, krb5_key_data * key_data);

c_proto krb5_error_code krb5_dbe_find_mkey(krb5_context context, krb5_db_entry * entry, krb5_keyblock * * mkey);

c_proto krb5_error_code krb5_dbe_get_mkvno(krb5_context context, krb5_db_entry * entry, krb5_kvno * mkvno);

c_proto krb5_error_code krb5_dbe_lookup_mod_princ_data(krb5_context context, krb5_db_entry * entry, krb5_timestamp * mod_time, krb5_principal * mod_princ);

c_proto krb5_error_code krb5_dbe_update_mkvno(krb5_context context, krb5_db_entry * entry, krb5_kvno mkvno);

c_proto krb5_error_code krb5_dbe_update_last_pwd_change(krb5_context context, krb5_db_entry * entry, krb5_timestamp stamp);

c_proto krb5_error_code krb5_dbe_lookup_last_pwd_change(krb5_context context, krb5_db_entry * entry, krb5_timestamp * stamp);

c_proto krb5_error_code krb5_dbe_get_strings(krb5_context context, krb5_db_entry * entry, krb5_string_attr * * strings_out, int * count_out);

c_proto krb5_error_code krb5_dbe_set_string(krb5_context context, krb5_db_entry * entry, const char * key, const char * value);

c_proto krb5_error_code krb5_dbe_update_tl_data(krb5_context context, krb5_db_entry * entry, krb5_tl_data * new_tl_data);

c_proto krb5_error_code krb5_dbe_cpw(krb5_context kcontext, krb5_keyblock * master_key, krb5_key_salt_tuple * ks_tuple, int ks_tuple_count, char * passwd, int new_kvno, unsigned int keepold, krb5_db_entry * db_entry);

c_proto krb5_error_code krb5_dbe_crk(krb5_context context, krb5_keyblock * master_key, krb5_key_salt_tuple * ks_tuple, int ks_tuple_count, unsigned int keepold, krb5_db_entry * db_entry);

c_proto int krb5_db_get_key_data_kvno(krb5_context context, int count, krb5_key_data * data);

c_proto void krb5_dbe_sort_key_data(krb5_key_data * key_data, size_t key_data_length);

c_proto krb5_error_code krb5_dbe_make_alias_entry(krb5_context context, krb5_const_principal alias, krb5_const_principal target, krb5_db_entry * * out);

c_typedef char * kadm5_policy_t;

c_typedef long kadm5_ret_t;

c_struct _kadm5_principal_ent_t {
  krb5_principal principal;
  krb5_timestamp princ_expire_time;
  krb5_timestamp last_pwd_change;
  krb5_timestamp pw_expiration;
  krb5_deltat max_life;
  krb5_principal mod_name;
  krb5_timestamp mod_date;
  krb5_flags attributes;
  krb5_kvno kvno;
  krb5_kvno mkvno;
  char * policy;
  long aux_attributes;
  krb5_deltat max_renewable_life;
  krb5_timestamp last_success;
  krb5_timestamp last_failed;
  krb5_kvno fail_auth_count;
  krb5_int16 n_key_data;
  krb5_int16 n_tl_data;
  krb5_tl_data * tl_data;
  krb5_key_data * key_data;
};

c_typedef struct _kadm5_principal_ent_t * kadm5_principal_ent_t;

c_struct _kadm5_policy_ent_t {
  char * policy;
  long pw_min_life;
  long pw_max_life;
  long pw_min_length;
  long pw_min_classes;
  long pw_history_num;
  long policy_refcnt;
  krb5_kvno pw_max_fail;
  krb5_deltat pw_failcnt_interval;
  krb5_deltat pw_lockout_duration;
  krb5_flags attributes;
  krb5_deltat max_life;
  krb5_deltat max_renewable_life;
  char * allowed_keysalts;
  krb5_int16 n_tl_data;
  krb5_tl_data * tl_data;
};

c_typedef struct _kadm5_policy_ent_t kadm5_policy_ent_rec;

c_typedef struct _kadm5_policy_ent_t * kadm5_policy_ent_t;

c_struct _kadm5_config_params {
  long mask;
  char * realm;
  int kadmind_port;
  int kpasswd_port;
  char * admin_server;
  char * dbname;
  char * acl_file;
  char * dict_file;
  int mkey_from_kbd;
  char * stash_file;
  char * mkey_name;
  krb5_enctype enctype;
  krb5_deltat max_life;
  krb5_deltat max_rlife;
  krb5_timestamp expiration;
  krb5_flags flags;
  krb5_key_salt_tuple * keysalts;
  krb5_int32 num_keysalts;
  krb5_kvno kvno;
  bool_t iprop_enabled;
  uint32_t iprop_ulogsize;
  krb5_deltat iprop_poll_time;
  char * iprop_logfile;
  int iprop_port;
  int iprop_resync_timeout;
  char * kadmind_listen;
  char * kpasswd_listen;
  char * iprop_listen;
};

c_typedef struct _kadm5_config_params kadm5_config_params;

c_struct _kadm5_key_data {
  krb5_kvno kvno;
  krb5_keyblock key;
  krb5_keysalt salt;
};

c_typedef struct _kadm5_key_data kadm5_key_data;

c_proto kadm5_ret_t kadm5_create_principal(void * server_handle, kadm5_principal_ent_t ent, long mask, char * pass);

c_proto kadm5_ret_t kadm5_create_principal_3(void * server_handle, kadm5_principal_ent_t ent, long mask, int n_ks_tuple, krb5_key_salt_tuple * ks_tuple, char * pass);

c_proto kadm5_ret_t kadm5_delete_principal(void * server_handle, krb5_principal principal);

c_proto kadm5_ret_t kadm5_modify_principal(void * server_handle, kadm5_principal_ent_t ent, long mask);

c_proto kadm5_ret_t kadm5_rename_principal(void * server_handle, krb5_principal arg1, krb5_principal arg2);

c_proto kadm5_ret_t kadm5_get_principal(void * server_handle, krb5_principal principal, kadm5_principal_ent_t ent, long mask);

c_proto kadm5_ret_t kadm5_chpass_principal(void * server_handle, krb5_principal principal, char * pass);

c_proto kadm5_ret_t kadm5_chpass_principal_3(void * server_handle, krb5_principal principal, unsigned int keepold, int n_ks_tuple, krb5_key_salt_tuple * ks_tuple, char * pass);

c_proto kadm5_ret_t kadm5_randkey_principal(void * server_handle, krb5_principal principal, krb5_keyblock * * keyblocks, int * n_keys);

c_proto kadm5_ret_t kadm5_randkey_principal_3(void * server_handle, krb5_principal principal, unsigned int keepold, int n_ks_tuple, krb5_key_salt_tuple * ks_tuple, krb5_keyblock * * keyblocks, int * n_keys);

c_proto kadm5_ret_t kadm5_setkey_principal(void * server_handle, krb5_principal principal, krb5_keyblock * keyblocks, int n_keys);

c_proto kadm5_ret_t kadm5_setkey_principal_3(void * server_handle, krb5_principal principal, unsigned int keepold, int n_ks_tuple, krb5_key_salt_tuple * ks_tuple, krb5_keyblock * keyblocks, int n_keys);

c_proto kadm5_ret_t kadm5_setkey_principal_4(void * server_handle, krb5_principal principal, unsigned int keepold, kadm5_key_data * key_data, int n_key_data);

c_proto kadm5_ret_t kadm5_decrypt_key(void * server_handle, kadm5_principal_ent_t entry, krb5_int32 ktype, krb5_int32 stype, krb5_int32 kvno, krb5_keyblock * keyblock, krb5_keysalt * keysalt, int * kvnop);

c_proto kadm5_ret_t kadm5_get_policy(void * server_handle, kadm5_policy_t policy, kadm5_policy_ent_t ent);

c_proto kadm5_ret_t kadm5_free_policy_ent(void * server_handle, kadm5_policy_ent_t ent);

c_proto kadm5_ret_t kadm5_get_principal_keys(void * server_handle, krb5_principal principal, krb5_kvno kvno, kadm5_key_data * * key_data, int * n_key_data);

c_proto kadm5_ret_t kadm5_purgekeys(void * server_handle, krb5_principal principal, int keepkvno);

c_proto kadm5_ret_t kadm5_get_strings(void * server_handle, krb5_principal principal, krb5_string_attr * * strings_out, int * count_out);

c_proto kadm5_ret_t kadm5_set_string(void * server_handle, krb5_principal principal, const char * key, const char * value);

c_proto kadm5_ret_t kadm5_free_kadm5_key_data(krb5_context context, int n_key_data, kadm5_key_data * key_data);

c_proto kadm5_ret_t kadm5_create_alias(void * server_handle, krb5_principal alias, krb5_principal target);

c_proto krb5_error_code krb5_string_to_keysalts(const char * string, const char * tupleseps, const char * ksaltseps, krb5_boolean dups, krb5_key_salt_tuple * * ksaltp, krb5_int32 * nksaltp);

c_fwd struct pwqual_handle_st;

c_typedef struct pwqual_handle_st * pwqual_handle;

c_fwd struct kadm5_hook_handle_st;

c_typedef struct kadm5_hook_handle_st * kadm5_hook_handle;

c_struct _kadm5_server_handle_t {
  krb5_ui_4 magic_number;
  krb5_ui_4 struct_version;
  krb5_ui_4 api_version;
  krb5_context context;
  krb5_principal current_caller;
  kadm5_config_params params;
  struct _kadm5_server_handle_t * lhandle;
  char * * db_args;
  pwqual_handle * qual_handles;
  kadm5_hook_handle * hook_handles;
};

c_typedef struct _kadm5_server_handle_t * kadm5_server_handle_t;

c_struct _osa_pw_hist_t {
  int n_key_data;
  krb5_key_data * key_data;
};

c_typedef struct _osa_pw_hist_t osa_pw_hist_ent;

c_typedef struct _osa_pw_hist_t * osa_pw_hist_t;

c_struct _osa_princ_ent_t {
  int version;
  char * policy;
  long aux_attributes;
  unsigned int old_key_len;
  unsigned int old_key_next;
  krb5_kvno admin_history_kvno;
  osa_pw_hist_ent * old_keys;
};

c_typedef struct _osa_princ_ent_t osa_princ_ent_rec;

c_typedef struct _osa_princ_ent_t * osa_princ_ent_t;

c_proto kadm5_ret_t passwd_check(kadm5_server_handle_t handle, const char * pass, kadm5_policy_ent_t policy, krb5_principal principal);

c_proto krb5_error_code kdb_get_active_mkey(kadm5_server_handle_t handle, krb5_kvno * act_kvno_out, krb5_keyblock * * act_mkey_out);

c_proto krb5_error_code kdb_get_hist_key(kadm5_server_handle_t handle, krb5_keyblock * * keyblocks_out, krb5_kvno * kvno_out);

c_proto void kdb_free_keyblocks(kadm5_server_handle_t handle, krb5_keyblock * keyblocks);

c_proto krb5_error_code kdb_get_entry(kadm5_server_handle_t handle, krb5_principal principal, krb5_db_entry * * kdb, osa_princ_ent_rec * adb);

c_proto krb5_error_code kdb_free_entry(kadm5_server_handle_t handle, krb5_db_entry * kdb, osa_princ_ent_rec * adb);

c_proto krb5_error_code kdb_put_entry(kadm5_server_handle_t handle, krb5_db_entry * kdb, osa_princ_ent_rec * adb);

c_proto krb5_error_code kdb_delete_entry(kadm5_server_handle_t handle, krb5_principal name);

c_proto kadm5_ret_t krb5_copy_key_data_contents(krb5_context context, krb5_key_data * from, krb5_key_data * to);

c_proto kadm5_ret_t krb5_free_key_data_contents(krb5_context context, krb5_key_data * key);

c_proto kadm5_ret_t k5_kadm5_hook_chpass(krb5_context context, kadm5_hook_handle * handles, int stage, krb5_principal princ, krb5_boolean keepold, int n_ks_tuple, krb5_key_salt_tuple * ks_tuple, const char * newpass);

c_proto kadm5_ret_t k5_kadm5_hook_create(krb5_context context, kadm5_hook_handle * handles, int stage, kadm5_principal_ent_t princ, long mask, int n_ks_tuple, krb5_key_salt_tuple * ks_tuple, const char * newpass);

c_proto kadm5_ret_t k5_kadm5_hook_modify(krb5_context context, kadm5_hook_handle * handles, int stage, kadm5_principal_ent_t princ, long mask);

c_proto kadm5_ret_t k5_kadm5_hook_remove(krb5_context context, kadm5_hook_handle * handles, int stage, krb5_principal princ);

c_proto kadm5_ret_t k5_kadm5_hook_rename(krb5_context context, kadm5_hook_handle * handles, int stage, krb5_principal oprinc, krb5_principal nprinc);

c_proto kadm5_ret_t k5_kadm5_hook_alias(krb5_context context, kadm5_hook_handle * handles, int stage, krb5_principal alias, krb5_principal target);

c_enum kadm5_hook_stage { KADM5_HOOK_STAGE_PRECOMMIT, KADM5_HOOK_STAGE_POSTCOMMIT };

c_global extern krb5_principal master_princ;

c_global extern krb5_principal hist_princ;

c_global extern krb5_keyblock master_keyblock;

c_global extern krb5_db_entry master_db;

c_proto static int decrypt_key_data(krb5_context context, int n_key_data, krb5_key_data * key_data, krb5_keyblock * * keyblocks, int * n_keys);

c_fn kadm5_ret_t krb5_copy_key_data_contents(krb5_context context, krb5_key_data * from, krb5_key_data * to) {
  int i;
  int idx;
  *to = *from;
  idx = (from->key_data_ver == 1 ? 1 : 2);
  for (i = 0; i < idx; i++) {
    if (from->key_data_length[i]) {
      to->key_data_contents[i] = malloc(from->key_data_length[i]);
      if (to->key_data_contents[i] == ((void *)0)) {
        for (i = 0; i < idx; i++)
          zapfree(to->key_data_contents[i], to->key_data_length[i]);
        return 12;
      }
      memcpy(to->key_data_contents[i], from->key_data_contents[i], from->key_data_length[i]);
    }
  }
  return 0;
}

c_fn static krb5_tl_data * dup_tl_data(krb5_tl_data * tl) {
  krb5_tl_data * n;
  n = (krb5_tl_data *)malloc((sizeof(krb5_tl_data)));
  if (n == ((void *)0))
    return ((void *)0);
  n->tl_data_contents = malloc(tl->tl_data_length);
  if (n->tl_data_contents == ((void *)0)) {
    free(n);
    return ((void *)0);
  }
  memcpy(n->tl_data_contents, tl->tl_data_contents, tl->tl_data_length);
  n->tl_data_type = tl->tl_data_type;
  n->tl_data_length = tl->tl_data_length;
  n->tl_data_next = ((void *)0);
  return n;
}

c_fn static void cleanup_key_data(krb5_context context, int count, krb5_key_data * data) {
  int i;
  for (i = 0; i < count; i++)
    krb5_free_key_data_contents(context, &data[i]);
  free(data);
}

c_fn static krb5_boolean ks_tuple_present(int n_ks_tuple, krb5_key_salt_tuple * ks_tuple, krb5_key_salt_tuple * looking_for) {
  int i;
  for (i = 0; i < n_ks_tuple; i++) {
    if (ks_tuple[i].ks_enctype == looking_for->ks_enctype && ks_tuple[i].ks_salttype == looking_for->ks_salttype)
      return 1;
  }
  return 0;
}

c_fn static kadm5_ret_t get_policy(kadm5_server_handle_t handle, const char * name, kadm5_policy_ent_t policy_out, krb5_boolean * have_pol_out) {
  kadm5_ret_t ret;
  *have_pol_out = 0;
  if (name == ((void *)0))
    return 0;
  ret = kadm5_get_policy(handle->lhandle, (char *)name, policy_out);
  if (ret == 0)
    *have_pol_out = 1;
  return (ret == (43787533L)) ? 0 : ret;
}

c_fn static krb5_error_code apply_keysalt_policy(kadm5_server_handle_t handle, const char * policy, int n_ks_tuple, krb5_key_salt_tuple * ks_tuple, int * new_n_kstp, krb5_key_salt_tuple * * new_kstp) {
  krb5_error_code ret;
  kadm5_policy_ent_rec polent;
  krb5_boolean have_polent;
  int ak_n_ks_tuple = 0;
  int new_n_ks_tuple = 0;
  krb5_key_salt_tuple * ak_ks_tuple = ((void *)0);
  krb5_key_salt_tuple * new_ks_tuple = ((void *)0);
  krb5_key_salt_tuple * subset;
  int i;
  int m;
  if (new_n_kstp != ((void *)0)) {
    *new_n_kstp = 0;
    *new_kstp = ((void *)0);
  }
  memset(&polent, 0, (sizeof((polent))));
  ret = get_policy(handle, policy, &polent, &have_polent);
  if (ret)
    goto cleanup;
  if (polent.allowed_keysalts == ((void *)0)) {
    if (n_ks_tuple == 0) {
      n_ks_tuple = handle->params.num_keysalts;
      ks_tuple = handle->params.keysalts;
    }
    new_ks_tuple = k5calloc(n_ks_tuple, (sizeof((*new_ks_tuple))), &ret);
    if (new_ks_tuple == ((void *)0))
      goto cleanup;
    k5memcpy(new_ks_tuple, ks_tuple, n_ks_tuple * (sizeof((*new_ks_tuple))));
    new_n_ks_tuple = n_ks_tuple;
    ret = 0;
    goto cleanup;
  }
  ret = krb5_string_to_keysalts(polent.allowed_keysalts, ",", ((void *)0), 0, &ak_ks_tuple, &ak_n_ks_tuple);
  if (ret)
    goto cleanup;
  for (i = 0; i < n_ks_tuple; i++) {
    if (!ks_tuple_present(ak_n_ks_tuple, ak_ks_tuple, &ks_tuple[i])) {
      ret = (43787578L);
      goto cleanup;
    }
  }
  if (n_ks_tuple == 0) {
    new_n_ks_tuple = ak_n_ks_tuple;
    new_ks_tuple = ak_ks_tuple;
    ak_ks_tuple = ((void *)0);
    goto cleanup;
  }
  subset = calloc(n_ks_tuple, (sizeof((*subset))));
  if (subset == ((void *)0)) {
    ret = 12;
    goto cleanup;
  }
  for (m = 0, i = 0; i < ak_n_ks_tuple && m < n_ks_tuple; i++) {
    if (ks_tuple_present(n_ks_tuple, ks_tuple, &ak_ks_tuple[i]))
      subset[m++] = ak_ks_tuple[i];
  }
  new_ks_tuple = subset;
  new_n_ks_tuple = m;
  ret = 0;
  cleanup:
  if (have_polent)
    kadm5_free_policy_ent(handle->lhandle, &polent);
  free(ak_ks_tuple);
  if (new_n_kstp != ((void *)0)) {
    *new_n_kstp = new_n_ks_tuple;
    *new_kstp = new_ks_tuple;
  } else {
    free(new_ks_tuple);
  }
  return ret;
}

c_fn static void check_1_6_dummy(kadm5_principal_ent_t entry, long mask, int n_ks_tuple, krb5_key_salt_tuple * ks_tuple, char * * passptr) {
  int i;
  char * password = *passptr;
  if (password == ((void *)0) || !(mask & 16) || !(entry->attributes & 64))
    return;
  for (i = 0; (unsigned char)password[i] == i + 1; i++)
    ;
  if (password[i] != '\x00' || i != 255)
    return;
  *passptr = ((void *)0);
}

c_fn static int count_new_keys(int n_key_data, krb5_key_data * key_data) {
  int n;
  for (n = 1; n < n_key_data; n++) {
    if (key_data[n - 1].key_data_kvno != key_data[n].key_data_kvno)
      return n;
  }
  return n_key_data;
}

c_fn kadm5_ret_t kadm5_create_principal(void * server_handle, kadm5_principal_ent_t entry, long mask, char * password) {
  return kadm5_create_principal_3(server_handle, entry, mask, 0, ((void *)0), password);
}

c_fn kadm5_ret_t kadm5_create_principal_3(void * server_handle, kadm5_principal_ent_t entry, long mask, int n_ks_tuple, krb5_key_salt_tuple * ks_tuple, char * password) {
  krb5_db_entry * kdb;
  osa_princ_ent_rec adb;
  kadm5_policy_ent_rec polent;
  krb5_boolean have_polent = 0;
  krb5_timestamp now;
  krb5_tl_data * tl_data_tail;
  unsigned int ret;
  kadm5_server_handle_t handle = server_handle;
  krb5_keyblock * act_mkey;
  krb5_kvno act_kvno;
  int new_n_ks_tuple = 0;
  int i;
  krb5_key_salt_tuple * new_ks_tuple = ((void *)0);
  {
    kadm5_server_handle_t srvr = server_handle;
    if (srvr == ((void *)0))
      return (43787551L);
    if (srvr->magic_number != 305420288)
      return (43787551L);
    {
      if ((srvr->struct_version & 4294967040U) != 305419776)
        return (43787552L);
      if (srvr->struct_version < (305419776 | 1))
        return (43787553L);
      if (srvr->struct_version > (305419776 | 1))
        return (43787554L);
      if ((srvr->api_version & 4294967040U) != 305420032)
        return (43787555L);
      if (srvr->api_version < (305420032 | 2))
        return (43787557L);
      if (srvr->api_version > (305420032 | 4))
        return (43787559L);
    }
    ;
  }
  {
    kadm5_server_handle_t srvr = (kadm5_server_handle_t)server_handle;
    if (!srvr->current_caller)
      return (43787551L);
    if (!srvr->lhandle)
      return (43787551L);
  }
  ;
  krb5_clear_error_message(handle->context);
  check_1_6_dummy(entry, mask, n_ks_tuple, ks_tuple, &password);
  if (entry == ((void *)0))
    return 22;
  if (!(mask & 1) || (mask & 128) || (mask & 64) || (mask & 8) || (mask & 512) || (mask & 1024) || (mask & 16384) || (mask & 32768) || (mask & 65536))
    return (43787534L);
  if ((mask & 131072) && entry->n_key_data != 0)
    return (43787534L);
  if ((mask & 2048) && entry->policy == ((void *)0))
    return (43787534L);
  if ((mask & 2048) && (mask & 4096))
    return (43787534L);
  if ((mask & ~(1 | 2 | 4 | 8 | 16 | 32 | 64 | 128 | 256 | 512 | 1024 | 4096 | 2048 | 8192 | 262144 | 131072 | 65536)))
    return (43787534L);
  if (mask & 262144) {
    for (tl_data_tail = entry->tl_data; tl_data_tail != ((void *)0); tl_data_tail = tl_data_tail->tl_data_next) {
      if (tl_data_tail->tl_data_type < 256)
        return (43787567L);
    }
  }
  ret = kdb_get_entry(handle, entry->principal, &kdb, &adb);
  switch (ret) {
  case (43787532L):
    break;
  case 0:
    kdb_free_entry(handle, kdb, &adb);
  return (43787527L);
  default:
    return ret;
  }
  kdb = calloc(1, (sizeof((*kdb))));
  if (kdb == ((void *)0))
    return 12;
  kdb->mask = mask | 131072 | 1;
  memset(&adb, 0, (sizeof(osa_princ_ent_rec)));
  if ((mask & 2048)) {
    ret = get_policy(handle, entry->policy, &polent, &have_polent);
    if (ret)
      goto cleanup;
  }
  if (password) {
    ret = passwd_check(handle, password, have_polent ? &polent : ((void *)0), entry->principal);
    if (ret)
      goto cleanup;
  }
  if ((ret = krb5_timeofday(handle->context, &now)))
    goto cleanup;
  kdb->magic = 3688618971U;
  kdb->len = 38;
  if ((mask & 16))
    kdb->attributes = entry->attributes;
  else
    kdb->attributes = handle->params.flags;
  if ((mask & 32))
    kdb->max_life = entry->max_life;
  else
    kdb->max_life = handle->params.max_life;
  if (mask & 8192)
    kdb->max_renewable_life = entry->max_renewable_life;
  else
    kdb->max_renewable_life = handle->params.max_rlife;
  if ((mask & 2))
    kdb->expiration = entry->princ_expire_time;
  else
    kdb->expiration = handle->params.expiration;
  kdb->pw_expiration = 0;
  if (mask & 4) {
    kdb->pw_expiration = entry->pw_expiration;
  } else
    if (have_polent && polent.pw_max_life) {
      kdb->mask |= 4;
      kdb->pw_expiration = ts_incr(now, polent.pw_max_life);
    }
  kdb->last_success = 0;
  kdb->last_failed = 0;
  kdb->fail_auth_count = 0;
  ret = krb5_copy_principal(handle->context, entry->principal, &kdb->princ);
  if (ret)
    goto cleanup;
  if ((ret = krb5_dbe_update_last_pwd_change(handle->context, kdb, now)))
    goto cleanup;
  if (mask & 262144) {
    for (tl_data_tail = entry->tl_data; tl_data_tail; tl_data_tail = tl_data_tail->tl_data_next) {
      ret = krb5_dbe_update_tl_data(handle->context, kdb, tl_data_tail);
      if (ret)
        goto cleanup;
    }
  }
  ret = apply_keysalt_policy(handle, entry->policy, n_ks_tuple, ks_tuple, &new_n_ks_tuple, &new_ks_tuple);
  if (ret)
    goto cleanup;
  ret = kdb_get_active_mkey(handle, &act_kvno, &act_mkey);
  if (ret)
    goto cleanup;
  if (mask & 131072) {
    ((void)(sizeof((__assert_single_arg(entry->n_key_data == 0)))), __c_stmt_expr({ if (entry->n_key_data == 0) { } else __assert_fail("entry->n_key_data == 0", "svr_principal.c", 456, __PRETTY_FUNCTION__); }));
  } else
    if (password) {
      ret = krb5_dbe_cpw(handle->context, act_mkey, new_ks_tuple, new_n_ks_tuple, password, (mask & 256) ? entry->kvno : 1, 0, kdb);
    } else {
      ret = krb5_dbe_crk(handle->context, &master_keyblock, new_ks_tuple, new_n_ks_tuple, 0, kdb);
      if (mask & 256) {
        for (i = 0; i < kdb->n_key_data; i++)
          kdb->key_data[i].key_data_kvno = entry->kvno;
      }
    }
  if (ret)
    goto cleanup;
  ret = krb5_dbe_update_mkvno(handle->context, kdb, act_kvno);
  if (ret)
    goto cleanup;
  ret = k5_kadm5_hook_create(handle->context, handle->hook_handles, KADM5_HOOK_STAGE_PRECOMMIT, entry, mask, new_n_ks_tuple, new_ks_tuple, password);
  if (ret)
    goto cleanup;
  adb.admin_history_kvno = 2;
  if (mask & 2048) {
    adb.aux_attributes = 2048;
    adb.policy = entry->policy;
  }
  ret = kdb_put_entry(handle, kdb, &adb);
  (void)k5_kadm5_hook_create(handle->context, handle->hook_handles, KADM5_HOOK_STAGE_POSTCOMMIT, entry, mask, new_n_ks_tuple, new_ks_tuple, password);
  cleanup:
  free(new_ks_tuple);
  krb5_db_free_principal(handle->context, kdb);
  if (have_polent)
    (void)kadm5_free_policy_ent(handle->lhandle, &polent);
  return ret;
}

c_fn kadm5_ret_t kadm5_delete_principal(void * server_handle, krb5_principal principal) {
  unsigned int ret;
  kadm5_server_handle_t handle = server_handle;
  {
    kadm5_server_handle_t srvr = server_handle;
    if (srvr == ((void *)0))
      return (43787551L);
    if (srvr->magic_number != 305420288)
      return (43787551L);
    {
      if ((srvr->struct_version & 4294967040U) != 305419776)
        return (43787552L);
      if (srvr->struct_version < (305419776 | 1))
        return (43787553L);
      if (srvr->struct_version > (305419776 | 1))
        return (43787554L);
      if ((srvr->api_version & 4294967040U) != 305420032)
        return (43787555L);
      if (srvr->api_version < (305420032 | 2))
        return (43787557L);
      if (srvr->api_version > (305420032 | 4))
        return (43787559L);
    }
    ;
  }
  {
    kadm5_server_handle_t srvr = (kadm5_server_handle_t)server_handle;
    if (!srvr->current_caller)
      return (43787551L);
    if (!srvr->lhandle)
      return (43787551L);
  }
  ;
  krb5_clear_error_message(handle->context);
  if (principal == ((void *)0))
    return 22;
  if (krb5_principal_compare(handle->context, principal, master_princ))
    return (43787550L);
  ret = k5_kadm5_hook_remove(handle->context, handle->hook_handles, KADM5_HOOK_STAGE_PRECOMMIT, principal);
  if (ret)
    return ret;
  ret = kdb_delete_entry(handle, principal);
  if (ret == 0)
    (void)k5_kadm5_hook_remove(handle->context, handle->hook_handles, KADM5_HOOK_STAGE_POSTCOMMIT, principal);
  return ret;
}

c_fn kadm5_ret_t kadm5_modify_principal(void * server_handle, kadm5_principal_ent_t entry, long mask) {
  int ret;
  int ret2;
  int i;
  kadm5_policy_ent_rec pol;
  krb5_boolean have_pol = 0;
  krb5_db_entry * kdb;
  krb5_tl_data * tl_data_orig;
  osa_princ_ent_rec adb;
  kadm5_server_handle_t handle = server_handle;
  {
    kadm5_server_handle_t srvr = server_handle;
    if (srvr == ((void *)0))
      return (43787551L);
    if (srvr->magic_number != 305420288)
      return (43787551L);
    {
      if ((srvr->struct_version & 4294967040U) != 305419776)
        return (43787552L);
      if (srvr->struct_version < (305419776 | 1))
        return (43787553L);
      if (srvr->struct_version > (305419776 | 1))
        return (43787554L);
      if ((srvr->api_version & 4294967040U) != 305420032)
        return (43787555L);
      if (srvr->api_version < (305420032 | 2))
        return (43787557L);
      if (srvr->api_version > (305420032 | 4))
        return (43787559L);
    }
    ;
  }
  {
    kadm5_server_handle_t srvr = (kadm5_server_handle_t)server_handle;
    if (!srvr->current_caller)
      return (43787551L);
    if (!srvr->lhandle)
      return (43787551L);
  }
  ;
  krb5_clear_error_message(handle->context);
  if (entry == ((void *)0))
    return 22;
  if ((mask & 1) || (mask & 8) || (mask & 64) || (mask & 128) || (mask & 512) || (mask & 1024) || (mask & 131072) || (mask & 16384) || (mask & 32768))
    return (43787534L);
  if ((mask & ~(1 | 2 | 4 | 8 | 16 | 32 | 64 | 128 | 256 | 512 | 1024 | 4096 | 2048 | 8192 | 262144 | 131072 | 65536)))
    return (43787534L);
  if ((mask & 2048) && entry->policy == ((void *)0))
    return (43787534L);
  if ((mask & 2048) && (mask & 4096))
    return (43787534L);
  if (mask & 262144) {
    tl_data_orig = entry->tl_data;
    while (tl_data_orig) {
      if (tl_data_orig->tl_data_type < 256)
        return (43787567L);
      tl_data_orig = tl_data_orig->tl_data_next;
    }
  }
  ret = kdb_get_entry(handle, entry->principal, &kdb, &adb);
  if (ret)
    return (ret);
  kdb->mask = mask;
  if ((mask & 2048)) {
    ret = get_policy(handle, entry->policy, &pol, &have_pol);
    if (ret)
      goto done;
    adb.aux_attributes |= 2048;
    if (adb.policy)
      free(adb.policy);
    adb.policy = strdup(entry->policy);
  }
  if (mask & 4) {
    kdb->pw_expiration = entry->pw_expiration;
  } else
    if (have_pol) {
      kdb->mask |= 4;
      if (pol.pw_max_life) {
        ret = krb5_dbe_lookup_last_pwd_change(handle->context, kdb, &kdb->pw_expiration);
        if (ret)
          goto done;
        kdb->pw_expiration = ts_incr(kdb->pw_expiration, pol.pw_max_life);
      } else {
        kdb->pw_expiration = 0;
      }
    }
  if ((mask & 4096) && (adb.aux_attributes & 2048)) {
    free(adb.policy);
    adb.policy = ((void *)0);
    adb.aux_attributes &= ~2048;
    kdb->pw_expiration = 0;
  }
  if ((mask & 16))
    kdb->attributes = entry->attributes;
  if ((mask & 32))
    kdb->max_life = entry->max_life;
  if ((mask & 2))
    kdb->expiration = entry->princ_expire_time;
  if (mask & 8192)
    kdb->max_renewable_life = entry->max_renewable_life;
  if ((mask & 256)) {
    for (i = 0; i < kdb->n_key_data; i++)
      kdb->key_data[i].key_data_kvno = entry->kvno;
  }
  if (mask & 262144) {
    krb5_tl_data * tl;
    for (tl = entry->tl_data; tl; tl = tl->tl_data_next) {
      ret = krb5_dbe_update_tl_data(handle->context, kdb, tl);
      if (ret) {
        goto done;
      }
    }
  }
  if (mask & 65536) {
    if (entry->fail_auth_count != 0) {
      ret = (43787563L);
      goto done;
    }
    kdb->fail_auth_count = 0;
  }
  ret = k5_kadm5_hook_modify(handle->context, handle->hook_handles, KADM5_HOOK_STAGE_PRECOMMIT, entry, mask);
  if (ret)
    goto done;
  ret = kdb_put_entry(handle, kdb, &adb);
  if (ret)
    goto done;
  (void)k5_kadm5_hook_modify(handle->context, handle->hook_handles, KADM5_HOOK_STAGE_POSTCOMMIT, entry, mask);
  ret = 0;
  done:
  if (have_pol) {
    ret2 = kadm5_free_policy_ent(handle->lhandle, &pol);
    ret = ret ? ret : ret2;
  }
  kdb_free_entry(handle, kdb, &adb);
  return ret;
}

c_fn kadm5_ret_t kadm5_rename_principal(void * server_handle, krb5_principal source, krb5_principal target) {
  krb5_db_entry * kdb;
  osa_princ_ent_rec adb;
  krb5_error_code ret;
  kadm5_server_handle_t handle = server_handle;
  {
    kadm5_server_handle_t srvr = server_handle;
    if (srvr == ((void *)0))
      return (43787551L);
    if (srvr->magic_number != 305420288)
      return (43787551L);
    {
      if ((srvr->struct_version & 4294967040U) != 305419776)
        return (43787552L);
      if (srvr->struct_version < (305419776 | 1))
        return (43787553L);
      if (srvr->struct_version > (305419776 | 1))
        return (43787554L);
      if ((srvr->api_version & 4294967040U) != 305420032)
        return (43787555L);
      if (srvr->api_version < (305420032 | 2))
        return (43787557L);
      if (srvr->api_version > (305420032 | 4))
        return (43787559L);
    }
    ;
  }
  {
    kadm5_server_handle_t srvr = (kadm5_server_handle_t)server_handle;
    if (!srvr->current_caller)
      return (43787551L);
    if (!srvr->lhandle)
      return (43787551L);
  }
  ;
  krb5_clear_error_message(handle->context);
  if (source == ((void *)0) || target == ((void *)0))
    return 22;
  if ((ret = kdb_get_entry(handle, target, &kdb, &adb)) == 0) {
    kdb_free_entry(handle, kdb, &adb);
    return ((43787527L));
  }
  ret = k5_kadm5_hook_rename(handle->context, handle->hook_handles, KADM5_HOOK_STAGE_PRECOMMIT, source, target);
  if (ret)
    return ret;
  ret = krb5_db_rename_principal(handle->context, source, target);
  if (ret)
    return ret;
  ret = kdb_get_entry(handle, target, &kdb, &adb);
  if (ret)
    return ret;
  kdb->mask = 0;
  ret = kdb_put_entry(handle, kdb, &adb);
  kdb_free_entry(handle, kdb, &adb);
  if (ret)
    return ret;
  (void)k5_kadm5_hook_rename(handle->context, handle->hook_handles, KADM5_HOOK_STAGE_POSTCOMMIT, source, target);
  return 0;
}

c_fn kadm5_ret_t kadm5_get_principal(void * server_handle, krb5_principal principal, kadm5_principal_ent_t entry, long in_mask) {
  krb5_db_entry * kdb;
  osa_princ_ent_rec adb;
  krb5_error_code ret = 0;
  long mask;
  int i;
  kadm5_server_handle_t handle = server_handle;
  {
    kadm5_server_handle_t srvr = server_handle;
    if (srvr == ((void *)0))
      return (43787551L);
    if (srvr->magic_number != 305420288)
      return (43787551L);
    {
      if ((srvr->struct_version & 4294967040U) != 305419776)
        return (43787552L);
      if (srvr->struct_version < (305419776 | 1))
        return (43787553L);
      if (srvr->struct_version > (305419776 | 1))
        return (43787554L);
      if ((srvr->api_version & 4294967040U) != 305420032)
        return (43787555L);
      if (srvr->api_version < (305420032 | 2))
        return (43787557L);
      if (srvr->api_version > (305420032 | 4))
        return (43787559L);
    }
    ;
  }
  {
    kadm5_server_handle_t srvr = (kadm5_server_handle_t)server_handle;
    if (!srvr->current_caller)
      return (43787551L);
    if (!srvr->lhandle)
      return (43787551L);
  }
  ;
  krb5_clear_error_message(handle->context);
  mask = in_mask;
  memset(entry, 0, (sizeof((*entry))));
  if (principal == ((void *)0))
    return 22;
  if ((ret = kdb_get_entry(handle, principal, &kdb, &adb)))
    return ret;
  if ((mask & 2048) && adb.policy && (adb.aux_attributes & 2048)) {
    if ((entry->policy = strdup(adb.policy)) == ((void *)0)) {
      ret = 12;
      goto done;
    }
  }
  if (mask & 1024)
    entry->aux_attributes = adb.aux_attributes;
  if ((mask & 1) && (ret = krb5_copy_principal(handle->context, kdb->princ, &entry->principal))) {
    goto done;
  }
  if (mask & 2)
    entry->princ_expire_time = kdb->expiration;
  if ((mask & 8) && (ret = krb5_dbe_lookup_last_pwd_change(handle->context, kdb, &(entry->last_pwd_change)))) {
    goto done;
  }
  if (mask & 4)
    entry->pw_expiration = kdb->pw_expiration;
  if (mask & 32)
    entry->max_life = kdb->max_life;
  if ((mask & 128) || (mask & 64)) {
    ret = krb5_dbe_lookup_mod_princ_data(handle->context, kdb, &(entry->mod_date), &(entry->mod_name));
    if (ret) {
      goto done;
    }
    if (!(mask & 64))
      entry->mod_date = 0;
    if (!(mask & 128)) {
      krb5_free_principal(handle->context, entry->mod_name);
      entry->mod_name = ((void *)0);
    }
  }
  if (mask & 16)
    entry->attributes = kdb->attributes;
  if (mask & 256)
    for (entry->kvno = 0, i = 0; i < kdb->n_key_data; i++)
      if ((krb5_kvno)kdb->key_data[i].key_data_kvno > entry->kvno)
        entry->kvno = kdb->key_data[i].key_data_kvno;
  if (mask & 512) {
    ret = krb5_dbe_get_mkvno(handle->context, kdb, &entry->mkvno);
    if (ret)
      goto done;
  }
  if (mask & 8192)
    entry->max_renewable_life = kdb->max_renewable_life;
  if (mask & 16384)
    entry->last_success = kdb->last_success;
  if (mask & 32768)
    entry->last_failed = kdb->last_failed;
  if (mask & 65536)
    entry->fail_auth_count = kdb->fail_auth_count;
  if (mask & 262144) {
    krb5_tl_data * tl;
    krb5_tl_data * tl2;
    entry->tl_data = ((void *)0);
    tl = kdb->tl_data;
    while (tl) {
      if (tl->tl_data_type > 255) {
        if ((tl2 = dup_tl_data(tl)) == ((void *)0)) {
          ret = 12;
          goto done;
        }
        tl2->tl_data_next = entry->tl_data;
        entry->tl_data = tl2;
        entry->n_tl_data++;
      }
      tl = tl->tl_data_next;
    }
  }
  if (mask & 131072) {
    entry->n_key_data = kdb->n_key_data;
    if (entry->n_key_data) {
      entry->key_data = k5calloc(entry->n_key_data, (sizeof(krb5_key_data)), &ret);
      if (entry->key_data == ((void *)0))
        goto done;
    } else
      entry->key_data = ((void *)0);
    for (i = 0; i < entry->n_key_data; i++)
      ret = krb5_copy_key_data_contents(handle->context, &kdb->key_data[i], &entry->key_data[i]);
    if (ret)
      goto done;
  }
  ret = 0;
  done:
  if (ret && entry->principal) {
    krb5_free_principal(handle->context, entry->principal);
    entry->principal = ((void *)0);
  }
  kdb_free_entry(handle, kdb, &adb);
  return ret;
}

c_fn static kadm5_ret_t check_pw_reuse(krb5_context context, krb5_keyblock * hist_keyblocks, int n_new_key_data, krb5_key_data * new_key_data, unsigned int n_pw_hist_data, osa_pw_hist_ent * pw_hist_data) {
  unsigned int x;
  unsigned int y;
  unsigned int z;
  krb5_keyblock newkey;
  krb5_keyblock histkey;
  krb5_keyblock * kb;
  krb5_key_data * key_data;
  krb5_error_code ret;
  ((void)(sizeof((__assert_single_arg(n_new_key_data >= 0)))), __c_stmt_expr({ if (n_new_key_data >= 0) { } else __assert_fail("n_new_key_data >= 0", "svr_principal.c", 934, __PRETTY_FUNCTION__); }));
  for (x = 0; x < (unsigned int)n_new_key_data; x++) {
    if (new_key_data[x].key_data_kvno != new_key_data[0].key_data_kvno)
      break;
    ret = krb5_dbe_decrypt_key_data(context, ((void *)0), &(new_key_data[x]), &newkey, ((void *)0));
    if (ret)
      return (ret);
    for (y = 0; y < n_pw_hist_data; y++) {
      for (z = 0; z < (unsigned int)pw_hist_data[y].n_key_data; z++) {
        for (kb = hist_keyblocks; kb->enctype != 0; kb++) {
          key_data = &pw_hist_data[y].key_data[z];
          ret = krb5_dbe_decrypt_key_data(context, kb, key_data, &histkey, ((void *)0));
          if (ret)
            continue;
          if (newkey.length == histkey.length && newkey.enctype == histkey.enctype && memcmp(newkey.contents, histkey.contents, histkey.length) == 0) {
            krb5_free_keyblock_contents(context, &histkey);
            krb5_free_keyblock_contents(context, &newkey);
            return (43787545L);
          }
          krb5_free_keyblock_contents(context, &histkey);
        }
      }
    }
    krb5_free_keyblock_contents(context, &newkey);
  }
  return (0);
}

c_fn static void free_history_entry(krb5_context context, osa_pw_hist_ent * hist) {
  int i;
  for (i = 0; i < hist->n_key_data; i++)
    krb5_free_key_data_contents(context, &hist->key_data[i]);
  free(hist->key_data);
}

c_fn static int create_history_entry(krb5_context context, krb5_keyblock * hist_key, int n_key_data, krb5_key_data * key_data, osa_pw_hist_ent * hist_out) {
  int i;
  krb5_error_code ret = 0;
  krb5_keyblock key;
  krb5_keysalt salt;
  krb5_ui_2 kvno;
  osa_pw_hist_ent hist;
  hist_out->key_data = ((void *)0);
  hist_out->n_key_data = 0;
  if (n_key_data < 0)
    return 22;
  memset(&key, 0, (sizeof((key))));
  memset(&hist, 0, (sizeof((hist))));
  if (n_key_data == 0)
    goto cleanup;
  hist.key_data = k5calloc(n_key_data, (sizeof(krb5_key_data)), &ret);
  if (hist.key_data == ((void *)0))
    goto cleanup;
  kvno = key_data[0].key_data_kvno;
  for (i = 0; i < n_key_data; i++) {
    if (key_data[i].key_data_kvno < kvno)
      break;
    ret = krb5_dbe_decrypt_key_data(context, ((void *)0), &key_data[i], &key, &salt);
    if (ret)
      goto cleanup;
    ret = krb5_dbe_encrypt_key_data(context, hist_key, &key, &salt, key_data[i].key_data_kvno, &hist.key_data[hist.n_key_data]);
    if (ret)
      goto cleanup;
    hist.n_key_data++;
    krb5_free_keyblock_contents(context, &key);
  }
  *hist_out = hist;
  hist.n_key_data = 0;
  hist.key_data = ((void *)0);
  cleanup:
  krb5_free_keyblock_contents(context, &key);
  free_history_entry(context, &hist);
  return ret;
}

c_fn static kadm5_ret_t add_to_history(krb5_context context, krb5_kvno hist_kvno, osa_princ_ent_t adb, kadm5_policy_ent_t pol, osa_pw_hist_ent * pw) {
  osa_pw_hist_ent * histp;
  uint32_t nhist;
  unsigned int i;
  unsigned int knext;
  unsigned int nkeys;
  nhist = pol->pw_history_num;
  if (nhist <= 1)
    return 0;
  if (adb->admin_history_kvno != hist_kvno) {
    free(adb->old_keys);
    adb->old_keys = ((void *)0);
    adb->old_key_len = 0;
    adb->old_key_next = 0;
    adb->admin_history_kvno = hist_kvno;
  }
  nkeys = adb->old_key_len;
  knext = adb->old_key_next;
  if (nkeys + 1 < nhist) {
    if (adb->old_keys == ((void *)0)) {
      adb->old_keys = (osa_pw_hist_ent *)malloc((nkeys + 1) * (sizeof(osa_pw_hist_ent)));
    } else {
      adb->old_keys = (osa_pw_hist_ent *)realloc(adb->old_keys, (nkeys + 1) * (sizeof(osa_pw_hist_ent)));
    }
    if (adb->old_keys == ((void *)0))
      return (12);
    memset(&adb->old_keys[nkeys], 0, (sizeof(osa_pw_hist_ent)));
    nkeys = ++adb->old_key_len;
    for (i = nkeys - 1; i > knext; i.-) {
      adb->old_keys[i] = adb->old_keys[i - 1];
    }
    memset(&adb->old_keys[knext], 0, (sizeof(osa_pw_hist_ent)));
  } else
    if (nkeys + 1 > nhist) {
      int j;
      osa_pw_hist_t tmp;
      tmp = (osa_pw_hist_ent *)malloc((nhist - 1) * (sizeof(osa_pw_hist_ent)));
      if (tmp == ((void *)0))
        return 12;
      for (i = 0; i < nhist - 1; i++) {
        j = (i + nkeys + knext - (nhist - 1)) % nkeys;
        tmp[i] = adb->old_keys[j];
      }
      for (i = 0; i < nkeys - (nhist - 1); i++) {
        j = (i + nkeys + knext) % nkeys;
        histp = &adb->old_keys[j];
        for (j = 0; j < histp->n_key_data; j++) {
          krb5_free_key_data_contents(context, &histp->key_data[j]);
        }
        free(histp->key_data);
      }
      free(adb->old_keys);
      adb->old_keys = tmp;
      nkeys = adb->old_key_len = nhist - 1;
      knext = adb->old_key_next = 0;
    }
  if (knext + 1 > nkeys)
    knext = adb->old_key_next = 0;
  histp = &adb->old_keys[knext];
  for (i = 0; i < (unsigned int)histp->n_key_data; i++)
    krb5_free_key_data_contents(context, &histp->key_data[i]);
  free(histp->key_data);
  adb->old_keys[knext] = *pw;
  if (++adb->old_key_next == nhist - 1)
    adb->old_key_next = 0;
  return (0);
}

c_fn kadm5_ret_t kadm5_chpass_principal(void * server_handle, krb5_principal principal, char * password) {
  return kadm5_chpass_principal_3(server_handle, principal, 0, 0, ((void *)0), password);
}

c_fn kadm5_ret_t kadm5_chpass_principal_3(void * server_handle, krb5_principal principal, unsigned int keepold, int n_ks_tuple, krb5_key_salt_tuple * ks_tuple, char * password) {
  krb5_timestamp now;
  kadm5_policy_ent_rec pol;
  osa_princ_ent_rec adb;
  krb5_db_entry * kdb;
  int ret;
  int ret2;
  int hist_added;
  krb5_boolean have_pol = 0;
  kadm5_server_handle_t handle = server_handle;
  osa_pw_hist_ent hist;
  krb5_keyblock * act_mkey;
  krb5_keyblock * hist_keyblocks = ((void *)0);
  krb5_kvno act_kvno;
  krb5_kvno hist_kvno;
  int new_n_ks_tuple = 0;
  krb5_key_salt_tuple * new_ks_tuple = ((void *)0);
  {
    kadm5_server_handle_t srvr = server_handle;
    if (srvr == ((void *)0))
      return (43787551L);
    if (srvr->magic_number != 305420288)
      return (43787551L);
    {
      if ((srvr->struct_version & 4294967040U) != 305419776)
        return (43787552L);
      if (srvr->struct_version < (305419776 | 1))
        return (43787553L);
      if (srvr->struct_version > (305419776 | 1))
        return (43787554L);
      if ((srvr->api_version & 4294967040U) != 305420032)
        return (43787555L);
      if (srvr->api_version < (305420032 | 2))
        return (43787557L);
      if (srvr->api_version > (305420032 | 4))
        return (43787559L);
    }
    ;
  }
  {
    kadm5_server_handle_t srvr = (kadm5_server_handle_t)server_handle;
    if (!srvr->current_caller)
      return (43787551L);
    if (!srvr->lhandle)
      return (43787551L);
  }
  ;
  krb5_clear_error_message(handle->context);
  hist_added = 0;
  memset(&hist, 0, (sizeof((hist))));
  if (principal == ((void *)0) || password == ((void *)0))
    return 22;
  if ((krb5_principal_compare(handle->context, principal, hist_princ)) == 1)
    return (43787550L);
  if ((ret = kdb_get_entry(handle, principal, &kdb, &adb)))
    return (ret);
  kdb->mask = 131072 | 16 | 65536 | 4;
  ret = apply_keysalt_policy(handle, adb.policy, n_ks_tuple, ks_tuple, &new_n_ks_tuple, &new_ks_tuple);
  if (ret)
    goto done;
  if ((adb.aux_attributes & 2048)) {
    ret = get_policy(handle, adb.policy, &pol, &have_pol);
    if (ret)
      goto done;
  }
  if (have_pol) {
    ret = kdb_get_hist_key(handle, &hist_keyblocks, &hist_kvno);
    if (ret)
      goto done;
    ret = create_history_entry(handle->context, &hist_keyblocks[0], kdb->n_key_data, kdb->key_data, &hist);
    if (ret == (-1765328196L))
      ret = (43787530L);
    if (ret)
      goto done;
  }
  if ((ret = passwd_check(handle, password, have_pol ? &pol : ((void *)0), principal)))
    goto done;
  ret = kdb_get_active_mkey(handle, &act_kvno, &act_mkey);
  if (ret)
    goto done;
  ret = krb5_dbe_cpw(handle->context, act_mkey, new_ks_tuple, new_n_ks_tuple, password, 0, keepold, kdb);
  if (ret)
    goto done;
  ret = krb5_dbe_update_mkvno(handle->context, kdb, act_kvno);
  if (ret)
    goto done;
  kdb->attributes &= ~512;
  ret = krb5_timeofday(handle->context, &now);
  if (ret)
    goto done;
  kdb->pw_expiration = 0;
  if (have_pol) {
    ret = check_pw_reuse(handle->context, hist_keyblocks, kdb->n_key_data, kdb->key_data, 1, &hist);
    if (ret)
      goto done;
    if (pol.pw_history_num > 1) {
      if (adb.admin_history_kvno == hist_kvno) {
        ret = check_pw_reuse(handle->context, hist_keyblocks, kdb->n_key_data, kdb->key_data, adb.old_key_len, adb.old_keys);
        if (ret)
          goto done;
      }
      if (hist.n_key_data > 0) {
        ret = add_to_history(handle->context, hist_kvno, &adb, &pol, &hist);
        if (ret)
          goto done;
        hist_added = 1;
      }
    }
    if (pol.pw_max_life)
      kdb->pw_expiration = ts_incr(now, pol.pw_max_life);
  }
  ret = krb5_dbe_update_last_pwd_change(handle->context, kdb, now);
  if (ret)
    goto done;
  kdb->fail_auth_count = 0;
  if (hist_added)
    kdb->mask |= 4194304;
  ret = k5_kadm5_hook_chpass(handle->context, handle->hook_handles, KADM5_HOOK_STAGE_PRECOMMIT, principal, keepold, new_n_ks_tuple, new_ks_tuple, password);
  if (ret)
    goto done;
  if ((ret = kdb_put_entry(handle, kdb, &adb)))
    goto done;
  (void)k5_kadm5_hook_chpass(handle->context, handle->hook_handles, KADM5_HOOK_STAGE_POSTCOMMIT, principal, keepold, new_n_ks_tuple, new_ks_tuple, password);
  ret = 0;
  done:
  free(new_ks_tuple);
  if (!hist_added && hist.key_data)
    free_history_entry(handle->context, &hist);
  kdb_free_entry(handle, kdb, &adb);
  kdb_free_keyblocks(handle, hist_keyblocks);
  if (have_pol && (ret2 = kadm5_free_policy_ent(handle->lhandle, &pol)) && !ret)
    ret = ret2;
  return ret;
}

c_fn kadm5_ret_t kadm5_randkey_principal(void * server_handle, krb5_principal principal, krb5_keyblock * * keyblocks, int * n_keys) {
  return kadm5_randkey_principal_3(server_handle, principal, 0, 0, ((void *)0), keyblocks, n_keys);
}

c_fn kadm5_ret_t kadm5_randkey_principal_3(void * server_handle, krb5_principal principal, unsigned int keepold, int n_ks_tuple, krb5_key_salt_tuple * ks_tuple, krb5_keyblock * * keyblocks, int * n_keys) {
  krb5_db_entry * kdb;
  osa_princ_ent_rec adb;
  krb5_timestamp now;
  kadm5_policy_ent_rec pol;
  int ret;
  int n_new_keys;
  krb5_boolean have_pol = 0;
  kadm5_server_handle_t handle = server_handle;
  krb5_keyblock * act_mkey;
  krb5_kvno act_kvno;
  int new_n_ks_tuple = 0;
  krb5_key_salt_tuple * new_ks_tuple = ((void *)0);
  if (keyblocks)
    *keyblocks = ((void *)0);
  {
    kadm5_server_handle_t srvr = server_handle;
    if (srvr == ((void *)0))
      return (43787551L);
    if (srvr->magic_number != 305420288)
      return (43787551L);
    {
      if ((srvr->struct_version & 4294967040U) != 305419776)
        return (43787552L);
      if (srvr->struct_version < (305419776 | 1))
        return (43787553L);
      if (srvr->struct_version > (305419776 | 1))
        return (43787554L);
      if ((srvr->api_version & 4294967040U) != 305420032)
        return (43787555L);
      if (srvr->api_version < (305420032 | 2))
        return (43787557L);
      if (srvr->api_version > (305420032 | 4))
        return (43787559L);
    }
    ;
  }
  {
    kadm5_server_handle_t srvr = (kadm5_server_handle_t)server_handle;
    if (!srvr->current_caller)
      return (43787551L);
    if (!srvr->lhandle)
      return (43787551L);
  }
  ;
  krb5_clear_error_message(handle->context);
  if (principal == ((void *)0))
    return 22;
  if ((ret = kdb_get_entry(handle, principal, &kdb, &adb)))
    return (ret);
  kdb->mask = 131072 | 16 | 65536 | 4;
  ret = apply_keysalt_policy(handle, adb.policy, n_ks_tuple, ks_tuple, &new_n_ks_tuple, &new_ks_tuple);
  if (ret)
    goto done;
  if (krb5_principal_compare(handle->context, principal, hist_princ)) {
    if (keepold) {
      ret = (43787550L);
      goto done;
    }
    new_n_ks_tuple = 1;
  }
  ret = kdb_get_active_mkey(handle, &act_kvno, &act_mkey);
  if (ret)
    goto done;
  ret = krb5_dbe_crk(handle->context, act_mkey, new_ks_tuple, new_n_ks_tuple, keepold, kdb);
  if (ret)
    goto done;
  ret = krb5_dbe_update_mkvno(handle->context, kdb, act_kvno);
  if (ret)
    goto done;
  kdb->attributes &= ~512;
  ret = krb5_timeofday(handle->context, &now);
  if (ret)
    goto done;
  if ((adb.aux_attributes & 2048)) {
    ret = get_policy(handle, adb.policy, &pol, &have_pol);
    if (ret)
      goto done;
  }
  kdb->pw_expiration = 0;
  if (have_pol && pol.pw_max_life)
    kdb->pw_expiration = ts_incr(now, pol.pw_max_life);
  ret = krb5_dbe_update_last_pwd_change(handle->context, kdb, now);
  if (ret)
    goto done;
  kdb->fail_auth_count = 0;
  if (keyblocks) {
    n_new_keys = count_new_keys(kdb->n_key_data, kdb->key_data);
    ret = decrypt_key_data(handle->context, n_new_keys, kdb->key_data, keyblocks, n_keys);
    if (ret)
      goto done;
  }
  ret = k5_kadm5_hook_chpass(handle->context, handle->hook_handles, KADM5_HOOK_STAGE_PRECOMMIT, principal, keepold, new_n_ks_tuple, new_ks_tuple, ((void *)0));
  if (ret)
    goto done;
  if ((ret = kdb_put_entry(handle, kdb, &adb)))
    goto done;
  (void)k5_kadm5_hook_chpass(handle->context, handle->hook_handles, KADM5_HOOK_STAGE_POSTCOMMIT, principal, keepold, new_n_ks_tuple, new_ks_tuple, ((void *)0));
  ret = 0;
  done:
  free(new_ks_tuple);
  kdb_free_entry(handle, kdb, &adb);
  if (have_pol)
    kadm5_free_policy_ent(handle->lhandle, &pol);
  return ret;
}

c_fn kadm5_ret_t kadm5_setkey_principal(void * server_handle, krb5_principal principal, krb5_keyblock * keyblocks, int n_keys) {
  return kadm5_setkey_principal_3(server_handle, principal, 0, 0, ((void *)0), keyblocks, n_keys);
}

c_fn kadm5_ret_t kadm5_setkey_principal_3(void * server_handle, krb5_principal principal, unsigned int keepold, int n_ks_tuple, krb5_key_salt_tuple * ks_tuple, krb5_keyblock * keyblocks, int n_keys) {
  kadm5_key_data * key_data;
  kadm5_ret_t ret;
  int i;
  if (keyblocks == ((void *)0))
    return 22;
  if (n_ks_tuple) {
    if (n_ks_tuple != n_keys)
      return (43787573L);
    for (i = 0; i < n_ks_tuple; i++) {
      if (ks_tuple[i].ks_enctype != keyblocks[i].enctype)
        return (43787573L);
    }
  }
  key_data = calloc(n_keys, (sizeof(kadm5_key_data)));
  if (key_data == ((void *)0))
    return 12;
  for (i = 0; i < n_keys; i++) {
    key_data[i].key = keyblocks[i];
    key_data[i].salt.type = n_ks_tuple ? ks_tuple[i].ks_salttype : 0;
  }
  ret = kadm5_setkey_principal_4(server_handle, principal, keepold, key_data, n_keys);
  free(key_data);
  return ret;
}

c_fn static kadm5_ret_t make_ks_from_key_data(krb5_context context, kadm5_key_data * key_data, int n_key_data, krb5_key_salt_tuple * * out) {
  int i;
  krb5_key_salt_tuple * ks;
  *out = ((void *)0);
  ks = calloc(n_key_data, (sizeof((*ks))));
  if (ks == ((void *)0))
    return 12;
  for (i = 0; i < n_key_data; i++) {
    ks[i].ks_enctype = key_data[i].key.enctype;
    ks[i].ks_salttype = key_data[i].salt.type;
  }
  *out = ks;
  return 0;
}

c_fn kadm5_ret_t kadm5_setkey_principal_4(void * server_handle, krb5_principal principal, unsigned int keepold, kadm5_key_data * key_data, int n_key_data) {
  krb5_db_entry * kdb;
  osa_princ_ent_rec adb;
  krb5_timestamp now;
  kadm5_policy_ent_rec pol;
  krb5_key_data * new_key_data = ((void *)0);
  int i;
  int j;
  int ret;
  int n_new_key_data = 0;
  krb5_kvno kvno;
  krb5_boolean similar;
  krb5_boolean have_pol = 0;
  kadm5_server_handle_t handle = server_handle;
  krb5_keyblock * act_mkey;
  krb5_key_salt_tuple * ks_from_keys = ((void *)0);
  {
    kadm5_server_handle_t srvr = server_handle;
    if (srvr == ((void *)0))
      return (43787551L);
    if (srvr->magic_number != 305420288)
      return (43787551L);
    {
      if ((srvr->struct_version & 4294967040U) != 305419776)
        return (43787552L);
      if (srvr->struct_version < (305419776 | 1))
        return (43787553L);
      if (srvr->struct_version > (305419776 | 1))
        return (43787554L);
      if ((srvr->api_version & 4294967040U) != 305420032)
        return (43787555L);
      if (srvr->api_version < (305420032 | 2))
        return (43787557L);
      if (srvr->api_version > (305420032 | 4))
        return (43787559L);
    }
    ;
  }
  {
    kadm5_server_handle_t srvr = (kadm5_server_handle_t)server_handle;
    if (!srvr->current_caller)
      return (43787551L);
    if (!srvr->lhandle)
      return (43787551L);
  }
  ;
  krb5_clear_error_message(handle->context);
  if (principal == ((void *)0) || key_data == ((void *)0) || n_key_data == 0)
    return 22;
  if (hist_princ != ((void *)0) && krb5_principal_compare(handle->context, principal, hist_princ))
    return (43787550L);
  kvno = key_data[0].kvno;
  for (i = 1; i < n_key_data; i++) {
    if (key_data[i].kvno != kvno)
      return (43787579L);
  }
  ret = kdb_get_entry(handle, principal, &kdb, &adb);
  if (ret)
    return ret;
  kdb->mask = 131072 | 16 | 65536 | 4;
  if (kvno == 0) {
    for (i = 0; i < kdb->n_key_data; i++) {
      if (kdb->key_data[i].key_data_kvno > kvno)
        kvno = kdb->key_data[i].key_data_kvno;
    }
    kvno++;
  } else
    if (keepold) {
      for (i = 0; i < kdb->n_key_data; i++) {
        if (kdb->key_data[i].key_data_kvno == kvno) {
          ret = (43787579L);
          goto done;
        }
      }
    }
  ret = make_ks_from_key_data(handle->context, key_data, n_key_data, &ks_from_keys);
  if (ret)
    goto done;
  ret = apply_keysalt_policy(handle, adb.policy, n_key_data, ks_from_keys, ((void *)0), ((void *)0));
  free(ks_from_keys);
  if (ret)
    goto done;
  for (i = 0; i < n_key_data; i++) {
    for (j = i + 1; j < n_key_data; j++) {
      ret = krb5_c_enctype_compare(handle->context, key_data[i].key.enctype, key_data[j].key.enctype, &similar);
      if (ret)
        goto done;
      if (similar) {
        if (key_data[i].salt.type == key_data[j].salt.type) {
          ret = (43787571L);
          goto done;
        }
      }
    }
  }
  n_new_key_data = n_key_data + (keepold ? kdb->n_key_data : 0);
  new_key_data = calloc(n_new_key_data, (sizeof(krb5_key_data)));
  if (new_key_data == ((void *)0)) {
    n_new_key_data = 0;
    ret = 12;
    goto done;
  }
  n_new_key_data = 0;
  for (i = 0; i < n_key_data; i++) {
    ret = kdb_get_active_mkey(handle, ((void *)0), &act_mkey);
    if (ret)
      goto done;
    ret = krb5_dbe_encrypt_key_data(handle->context, act_mkey, &key_data[i].key, &key_data[i].salt, kvno, &new_key_data[i]);
    if (ret)
      goto done;
    n_new_key_data++;
  }
  if (keepold) {
    memcpy(new_key_data + n_new_key_data, kdb->key_data, kdb->n_key_data * (sizeof(krb5_key_data)));
    memset(kdb->key_data, 0, kdb->n_key_data * (sizeof(krb5_key_data)));
    krb5_dbe_sort_key_data(new_key_data, n_new_key_data);
  }
  cleanup_key_data(handle->context, kdb->n_key_data, kdb->key_data);
  kdb->key_data = new_key_data;
  kdb->n_key_data = n_new_key_data;
  new_key_data = ((void *)0);
  n_new_key_data = 0;
  kdb->attributes &= ~512;
  ret = krb5_timeofday(handle->context, &now);
  if (ret)
    goto done;
  if (adb.aux_attributes & 2048) {
    ret = get_policy(handle, adb.policy, &pol, &have_pol);
    if (ret)
      goto done;
  }
  kdb->pw_expiration = 0;
  if (have_pol && pol.pw_max_life)
    kdb->pw_expiration = ts_incr(now, pol.pw_max_life);
  ret = krb5_dbe_update_last_pwd_change(handle->context, kdb, now);
  if (ret)
    goto done;
  kdb->fail_auth_count = 0;
  ret = kdb_put_entry(handle, kdb, &adb);
  if (ret)
    goto done;
  ret = 0;
  done:
  cleanup_key_data(handle->context, n_new_key_data, new_key_data);
  kdb_free_entry(handle, kdb, &adb);
  if (have_pol)
    kadm5_free_policy_ent(handle->lhandle, &pol);
  return ret;
}

c_fn kadm5_ret_t kadm5_get_principal_keys(void * server_handle, krb5_principal principal, krb5_kvno kvno, kadm5_key_data * * key_data_out, int * n_key_data_out) {
  krb5_db_entry * kdb;
  osa_princ_ent_rec adb;
  kadm5_ret_t ret;
  kadm5_server_handle_t handle = server_handle;
  kadm5_key_data * key_data = ((void *)0);
  int i;
  int nkeys = 0;
  if (principal == ((void *)0) || key_data_out == ((void *)0) || n_key_data_out == ((void *)0))
    return 22;
  {
    kadm5_server_handle_t srvr = server_handle;
    if (srvr == ((void *)0))
      return (43787551L);
    if (srvr->magic_number != 305420288)
      return (43787551L);
    {
      if ((srvr->struct_version & 4294967040U) != 305419776)
        return (43787552L);
      if (srvr->struct_version < (305419776 | 1))
        return (43787553L);
      if (srvr->struct_version > (305419776 | 1))
        return (43787554L);
      if ((srvr->api_version & 4294967040U) != 305420032)
        return (43787555L);
      if (srvr->api_version < (305420032 | 2))
        return (43787557L);
      if (srvr->api_version > (305420032 | 4))
        return (43787559L);
    }
    ;
  }
  {
    kadm5_server_handle_t srvr = (kadm5_server_handle_t)server_handle;
    if (!srvr->current_caller)
      return (43787551L);
    if (!srvr->lhandle)
      return (43787551L);
  }
  ;
  if ((ret = kdb_get_entry(handle, principal, &kdb, &adb)))
    return (ret);
  key_data = calloc(kdb->n_key_data, (sizeof(kadm5_key_data)));
  if (key_data == ((void *)0)) {
    ret = 12;
    goto done;
  }
  for (i = 0, nkeys = 0; i < kdb->n_key_data; i++) {
    if (kvno != 0 && kvno != kdb->key_data[i].key_data_kvno)
      continue;
    key_data[nkeys].kvno = kdb->key_data[i].key_data_kvno;
    ret = krb5_dbe_decrypt_key_data(handle->context, ((void *)0), &kdb->key_data[i], &key_data[nkeys].key, &key_data[nkeys].salt);
    if (ret)
      goto done;
    nkeys++;
  }
  *n_key_data_out = nkeys;
  *key_data_out = key_data;
  key_data = ((void *)0);
  nkeys = 0;
  ret = 0;
  done:
  kdb_free_entry(handle, kdb, &adb);
  kadm5_free_kadm5_key_data(handle->context, nkeys, key_data);
  return ret;
}

c_fn static int decrypt_key_data(krb5_context context, int n_key_data, krb5_key_data * key_data, krb5_keyblock * * keyblocks, int * n_keys) {
  krb5_keyblock * keys;
  int ret;
  int i;
  keys = (krb5_keyblock *)malloc(n_key_data * (sizeof(krb5_keyblock)));
  if (keys == ((void *)0))
    return 12;
  memset(keys, 0, n_key_data * (sizeof(krb5_keyblock)));
  for (i = 0; i < n_key_data; i++) {
    ret = krb5_dbe_decrypt_key_data(context, ((void *)0), &key_data[i], &keys[i], ((void *)0));
    if (ret) {
      for (; i >= 0; i.-)
        krb5_free_keyblock_contents(context, &keys[i]);
      free(keys);
      return ret;
    }
  }
  *keyblocks = keys;
  if (n_keys)
    *n_keys = n_key_data;
  return 0;
}

c_fn kadm5_ret_t kadm5_decrypt_key(void * server_handle, kadm5_principal_ent_t entry, krb5_int32 ktype, krb5_int32 stype, krb5_int32 kvno, krb5_keyblock * keyblock, krb5_keysalt * keysalt, int * kvnop) {
  kadm5_server_handle_t handle = server_handle;
  krb5_db_entry dbent;
  krb5_key_data * key_data;
  krb5_keyblock * mkey_ptr;
  int ret;
  {
    kadm5_server_handle_t srvr = server_handle;
    if (srvr == ((void *)0))
      return (43787551L);
    if (srvr->magic_number != 305420288)
      return (43787551L);
    {
      if ((srvr->struct_version & 4294967040U) != 305419776)
        return (43787552L);
      if (srvr->struct_version < (305419776 | 1))
        return (43787553L);
      if (srvr->struct_version > (305419776 | 1))
        return (43787554L);
      if ((srvr->api_version & 4294967040U) != 305420032)
        return (43787555L);
      if (srvr->api_version < (305420032 | 2))
        return (43787557L);
      if (srvr->api_version > (305420032 | 4))
        return (43787559L);
    }
    ;
  }
  {
    kadm5_server_handle_t srvr = (kadm5_server_handle_t)server_handle;
    if (!srvr->current_caller)
      return (43787551L);
    if (!srvr->lhandle)
      return (43787551L);
  }
  ;
  if (entry->n_key_data == 0 || entry->key_data == ((void *)0))
    return 22;
  dbent.n_key_data = entry->n_key_data;
  dbent.key_data = entry->key_data;
  if ((ret = krb5_dbe_find_enctype(handle->context, &dbent, ktype, stype, kvno, &key_data)))
    return ret;
  dbent.tl_data = entry->tl_data;
  if ((ret = krb5_dbe_find_mkey(handle->context, &dbent, &mkey_ptr))) {
    if (krb5_db_fetch_mkey_list(handle->context, master_princ, &master_keyblock) == 0) {
      if ((ret = krb5_dbe_find_mkey(handle->context, &dbent, &mkey_ptr))) {
        return ret;
      }
    } else {
      return ret;
    }
  }
  if ((ret = krb5_dbe_decrypt_key_data(handle->context, ((void *)0), key_data, keyblock, keysalt)))
    return ret;
  if (ktype != -1)
    keyblock->enctype = ktype;
  if (kvnop)
    *kvnop = key_data->key_data_kvno;
  return 0;
}

c_fn kadm5_ret_t kadm5_purgekeys(void * server_handle, krb5_principal principal, int keepkvno) {
  kadm5_server_handle_t handle = server_handle;
  kadm5_ret_t ret;
  krb5_db_entry * kdb;
  osa_princ_ent_rec adb;
  krb5_key_data * old_keydata;
  int n_old_keydata;
  int i;
  int j;
  int k;
  {
    kadm5_server_handle_t srvr = server_handle;
    if (srvr == ((void *)0))
      return (43787551L);
    if (srvr->magic_number != 305420288)
      return (43787551L);
    {
      if ((srvr->struct_version & 4294967040U) != 305419776)
        return (43787552L);
      if (srvr->struct_version < (305419776 | 1))
        return (43787553L);
      if (srvr->struct_version > (305419776 | 1))
        return (43787554L);
      if ((srvr->api_version & 4294967040U) != 305420032)
        return (43787555L);
      if (srvr->api_version < (305420032 | 2))
        return (43787557L);
      if (srvr->api_version > (305420032 | 4))
        return (43787559L);
    }
    ;
  }
  {
    kadm5_server_handle_t srvr = (kadm5_server_handle_t)server_handle;
    if (!srvr->current_caller)
      return (43787551L);
    if (!srvr->lhandle)
      return (43787551L);
  }
  ;
  if (principal == ((void *)0))
    return 22;
  ret = kdb_get_entry(handle, principal, &kdb, &adb);
  if (ret)
    return (ret);
  if (keepkvno <= 0) {
    keepkvno = krb5_db_get_key_data_kvno(handle->context, kdb->n_key_data, kdb->key_data);
  }
  old_keydata = kdb->key_data;
  n_old_keydata = kdb->n_key_data;
  kdb->n_key_data = 0;
  kdb->key_data = calloc(n_old_keydata, (sizeof(krb5_key_data)));
  if (kdb->key_data == ((void *)0)) {
    ret = 12;
    goto done;
  }
  memset(kdb->key_data, 0, n_old_keydata * (sizeof(krb5_key_data)));
  for (i = 0, j = 0; i < n_old_keydata; i++) {
    if (old_keydata[i].key_data_kvno < keepkvno)
      continue;
    kdb->key_data[j] = old_keydata[i];
    for (k = 0; k < old_keydata[i].key_data_ver; k++) {
      old_keydata[i].key_data_contents[k] = ((void *)0);
    }
    j++;
  }
  kdb->n_key_data = j;
  cleanup_key_data(handle->context, n_old_keydata, old_keydata);
  kdb->mask = 131072;
  ret = kdb_put_entry(handle, kdb, &adb);
  if (ret)
    goto done;
  done:
  kdb_free_entry(handle, kdb, &adb);
  return ret;
}

c_fn kadm5_ret_t kadm5_get_strings(void * server_handle, krb5_principal principal, krb5_string_attr * * strings_out, int * count_out) {
  kadm5_server_handle_t handle = server_handle;
  kadm5_ret_t ret;
  krb5_db_entry * kdb = ((void *)0);
  *strings_out = ((void *)0);
  *count_out = 0;
  {
    kadm5_server_handle_t srvr = server_handle;
    if (srvr == ((void *)0))
      return (43787551L);
    if (srvr->magic_number != 305420288)
      return (43787551L);
    {
      if ((srvr->struct_version & 4294967040U) != 305419776)
        return (43787552L);
      if (srvr->struct_version < (305419776 | 1))
        return (43787553L);
      if (srvr->struct_version > (305419776 | 1))
        return (43787554L);
      if ((srvr->api_version & 4294967040U) != 305420032)
        return (43787555L);
      if (srvr->api_version < (305420032 | 2))
        return (43787557L);
      if (srvr->api_version > (305420032 | 4))
        return (43787559L);
    }
    ;
  }
  {
    kadm5_server_handle_t srvr = (kadm5_server_handle_t)server_handle;
    if (!srvr->current_caller)
      return (43787551L);
    if (!srvr->lhandle)
      return (43787551L);
  }
  ;
  if (principal == ((void *)0))
    return 22;
  ret = kdb_get_entry(handle, principal, &kdb, ((void *)0));
  if (ret)
    return ret;
  ret = krb5_dbe_get_strings(handle->context, kdb, strings_out, count_out);
  kdb_free_entry(handle, kdb, ((void *)0));
  return ret;
}

c_fn kadm5_ret_t kadm5_set_string(void * server_handle, krb5_principal principal, const char * key, const char * value) {
  kadm5_server_handle_t handle = server_handle;
  kadm5_ret_t ret;
  krb5_db_entry * kdb;
  osa_princ_ent_rec adb;
  {
    kadm5_server_handle_t srvr = server_handle;
    if (srvr == ((void *)0))
      return (43787551L);
    if (srvr->magic_number != 305420288)
      return (43787551L);
    {
      if ((srvr->struct_version & 4294967040U) != 305419776)
        return (43787552L);
      if (srvr->struct_version < (305419776 | 1))
        return (43787553L);
      if (srvr->struct_version > (305419776 | 1))
        return (43787554L);
      if ((srvr->api_version & 4294967040U) != 305420032)
        return (43787555L);
      if (srvr->api_version < (305420032 | 2))
        return (43787557L);
      if (srvr->api_version > (305420032 | 4))
        return (43787559L);
    }
    ;
  }
  {
    kadm5_server_handle_t srvr = (kadm5_server_handle_t)server_handle;
    if (!srvr->current_caller)
      return (43787551L);
    if (!srvr->lhandle)
      return (43787551L);
  }
  ;
  if (principal == ((void *)0) || key == ((void *)0))
    return 22;
  ret = kdb_get_entry(handle, principal, &kdb, &adb);
  if (ret)
    return ret;
  ret = krb5_dbe_set_string(handle->context, kdb, key, value);
  if (ret)
    goto done;
  kdb->mask = 262144;
  ret = kdb_put_entry(handle, kdb, &adb);
  done:
  kdb_free_entry(handle, kdb, &adb);
  return ret;
}

c_fn kadm5_ret_t kadm5_create_alias(void * server_handle, krb5_principal alias, krb5_principal target) {
  krb5_db_entry * kdb;
  osa_princ_ent_rec adb = { 0, 0, 0, 0, 0, 0, 0 };
  krb5_error_code ret;
  kadm5_server_handle_t handle = server_handle;
  {
    kadm5_server_handle_t srvr = server_handle;
    if (srvr == ((void *)0))
      return (43787551L);
    if (srvr->magic_number != 305420288)
      return (43787551L);
    {
      if ((srvr->struct_version & 4294967040U) != 305419776)
        return (43787552L);
      if (srvr->struct_version < (305419776 | 1))
        return (43787553L);
      if (srvr->struct_version > (305419776 | 1))
        return (43787554L);
      if ((srvr->api_version & 4294967040U) != 305420032)
        return (43787555L);
      if (srvr->api_version < (305420032 | 2))
        return (43787557L);
      if (srvr->api_version > (305420032 | 4))
        return (43787559L);
    }
    ;
  }
  {
    kadm5_server_handle_t srvr = (kadm5_server_handle_t)server_handle;
    if (!srvr->current_caller)
      return (43787551L);
    if (!srvr->lhandle)
      return (43787551L);
  }
  ;
  if (alias == ((void *)0) || target == ((void *)0))
    return 22;
  if (!krb5_realm_compare(handle->context, alias, target))
    return (43787583L);
  ret = kdb_get_entry(handle, alias, &kdb, ((void *)0));
  if (!ret) {
    kdb_free_entry(handle, kdb, ((void *)0));
    return (43787527L);
  }
  ret = k5_kadm5_hook_alias(handle->context, handle->hook_handles, KADM5_HOOK_STAGE_PRECOMMIT, alias, target);
  if (ret)
    return ret;
  ret = krb5_dbe_make_alias_entry(handle->context, alias, target, &kdb);
  if (ret)
    return ret;
  ret = kdb_put_entry(handle, kdb, &adb);
  krb5_db_free_principal(handle->context, kdb);
  if (ret)
    return ret;
  (void)k5_kadm5_hook_alias(handle->context, handle->hook_handles, KADM5_HOOK_STAGE_POSTCOMMIT, alias, target);
  return 0;
}

c_tu_end sourceTU

end Krb5.LibKadm5Srv.SvrPrincipal
