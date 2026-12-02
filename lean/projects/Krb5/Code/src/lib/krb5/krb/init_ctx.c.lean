import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibKrb5Krb.InitCtx

open C99

c_tu_begin sourceTU "src/lib/krb5/krb/init_ctx.c"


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

c_pp "extern char * strtok_r(char *restrict, const char *restrict, char **restrict) __attribute__((nothrow, nonnull(2, 3)));"
c_proto extern char * strtok_r(char * __s, const char * __delim, char * * __save_ptr);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_pp "extern char * strerror(int) __attribute__((nothrow));"
c_proto extern char * strerror(int __errnum);

c_pp "extern int strcasecmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcasecmp(const char * __s1, const char * __s2);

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

c_struct krb5_principal_data {
  krb5_magic magic;
  krb5_data realm;
  krb5_data * data;
  krb5_int32 length;
  krb5_int32 type;
};

c_typedef struct krb5_principal_data krb5_principal_data;

c_typedef const krb5_principal_data * krb5_const_principal;

c_fwd struct _krb5_context;

c_typedef struct _krb5_context * krb5_context;

c_proto krb5_boolean krb5_c_valid_enctype(krb5_enctype ktype);

c_struct _krb5_authdata {
  krb5_magic magic;
  krb5_authdatatype ad_type;
  unsigned int length;
  krb5_octet * contents;
};

c_typedef struct _krb5_authdata krb5_authdata;

c_proto krb5_error_code krb5_init_context(krb5_context * context);

c_proto krb5_error_code krb5_init_secure_context(krb5_context * context);

c_proto krb5_error_code krb5_init_context_profile(struct _profile_t * profile, krb5_flags flags, krb5_context * context);

c_proto void krb5_free_context(krb5_context context);

c_proto krb5_error_code krb5_set_default_tgs_enctypes(krb5_context context, const krb5_enctype * etypes);

c_proto krb5_error_code krb5_get_permitted_enctypes(krb5_context context, krb5_enctype * * ktypes);

c_proto void krb5_free_enctypes(krb5_context context, krb5_enctype * val);

c_proto krb5_error_code krb5_string_to_enctype(char * string, krb5_enctype * enctypep);

c_proto krb5_error_code krb5_string_to_deltat(char * string, krb5_deltat * deltatp);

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

c_proto long profile_get_string(profile_t profile, const char * name, const char * subname, const char * subsubname, const char * def_val, char * * ret_string);

c_proto long profile_get_integer(profile_t profile, const char * name, const char * subname, const char * subsubname, int def_val, int * ret_default);

c_proto long profile_get_boolean(profile_t profile, const char * name, const char * subname, const char * subsubname, int def_val, int * ret_default);

c_proto void profile_release_string(char * str);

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

c_proto krb5_error_code krb5int_init_context_kdc(krb5_context * arg0);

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

c_proto krb5_error_code krb5_get_default_in_tkt_ktypes(krb5_context arg0, krb5_enctype * * arg1);

c_proto krb5_error_code krb5_get_tgs_ktypes(krb5_context arg0, krb5_const_principal arg1, krb5_enctype * * arg2);

c_proto krb5_boolean krb5_is_permitted_enctype(krb5_context arg0, krb5_enctype arg1);

c_proto krb5_boolean krb5int_c_weak_enctype(krb5_enctype arg0);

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

c_proto krb5_error_code krb5int_parse_enctype_list(krb5_context context, const char * profkey, char * profstr, krb5_enctype * default_list, krb5_enctype * * result);

c_proto krb5_boolean k5_etypes_contains(const krb5_enctype * list, krb5_enctype etype);

c_proto void k5_ccselect_free_context(krb5_context context);

c_proto krb5_error_code k5_copy_etypes(const krb5_enctype * old_list, krb5_enctype * * new_list);

c_struct canonprinc {
  krb5_const_principal princ;
  krb5_boolean no_hostrealm;
  krb5_boolean subst_defrealm;
  int step;
  char * canonhost;
  char * realm;
  krb5_principal_data copy;
  krb5_data components[2];
};

c_fn static inline void free_canonprinc(struct canonprinc * iter) {
  free(iter->canonhost);
  free(iter->realm);
}

c_proto krb5_error_code k5_expand_path_tokens(krb5_context context, const char * path_in, char * * path_out);

c_proto krb5_error_code k5_os_init_context(krb5_context context, profile_t profile, krb5_flags flags);

c_proto void k5_os_free_context(krb5_context arg0);

c_proto void k5_init_trace(krb5_context context);

c_proto void k5_hostrealm_free_context(krb5_context arg0);

c_proto void k5_localauth_free_context(krb5_context arg0);

c_global char krb5_brand[50] = "KRB5_BRAND: master 1.23-prerelease [date unknown]";

c_proto krb5_error_code krb5int_initialize_library(void);

c_global static krb5_enctype default_enctype_list[9] = {
  18, 17, 20, 19, 16, 23, 25, 26,
  0
};

c_fn static krb5_error_code get_integer(krb5_context ctx, const char * name, int def_val, int * int_out) {
  krb5_error_code retval;
  retval = profile_get_integer(ctx->profile, "libdefaults", name, ((void *)0), def_val, int_out);
  if (retval)
    do {
      if (ctx->trace_callback != ((void *)0))
        krb5int_trace(ctx, "Bad value of {str} from [{str}] in conf file: {kerr}", name, "libdefaults", retval);
    } while (0);
  return retval;
}

c_fn static krb5_error_code get_boolean(krb5_context ctx, const char * name, int def_val, int * boolean_out) {
  krb5_error_code retval;
  retval = profile_get_boolean(ctx->profile, "libdefaults", name, ((void *)0), def_val, boolean_out);
  if (retval)
    do {
      if (ctx->trace_callback != ((void *)0))
        krb5int_trace(ctx, "Bad value of {str} from [{str}] in conf file: {kerr}", name, "libdefaults", retval);
    } while (0);
  return retval;
}

c_fn static krb5_error_code get_tristate(krb5_context ctx, const char * name, const char * third_option, int third_option_val, int def_val, int * val_out) {
  krb5_error_code retval;
  char * str;
  int match;
  retval = profile_get_boolean(ctx->profile, "libdefaults", name, ((void *)0), def_val, val_out);
  if (retval != (-1429577700L))
    return retval;
  retval = profile_get_string(ctx->profile, "libdefaults", name, ((void *)0), ((void *)0), &str);
  if (retval)
    return retval;
  match = (strcasecmp(third_option, str) == 0);
  free(str);
  if (!match)
    return 22;
  *val_out = third_option_val;
  return 0;
}

c_fn krb5_error_code krb5_init_context(krb5_context * context) {
  int my_zero = (krb5_brand[0] == 0);
  return krb5_init_context_profile(((void *)0), my_zero, context);
}

c_fn krb5_error_code krb5_init_secure_context(krb5_context * context) {
  return krb5_init_context_profile(((void *)0), 1, context);
}

c_fn krb5_error_code krb5int_init_context_kdc(krb5_context * context) {
  return krb5_init_context_profile(((void *)0), 2, context);
}

c_fn krb5_error_code krb5_init_context_profile(profile_t profile, krb5_flags flags, krb5_context * context_out) {
  krb5_context ctx = 0;
  krb5_error_code retval;
  int tmp;
  char * plugin_dir = ((void *)0);
  char * timeout_str = ((void *)0);
  {
    uint64_t i64;
    ((void)(sizeof((__assert_single_arg((sizeof((i64))) == 8)))), __c_stmt_expr({ if ((sizeof((i64))) == 8) { } else __assert_fail("sizeof(i64) == 8", "init_ctx.c", 170, __PRETTY_FUNCTION__); }));
    i64 = 0, i64.-, i64 >>= 62;
    ((void)(sizeof((__assert_single_arg(i64 == 3)))), __c_stmt_expr({ if (i64 == 3) { } else __assert_fail("i64 == 3", "init_ctx.c", 172, __PRETTY_FUNCTION__); }));
    i64 = 1, i64 <<= 31, i64 <<= 31, i64 <<= 1;
    ((void)(sizeof((__assert_single_arg(i64 != 0)))), __c_stmt_expr({ if (i64 != 0) { } else __assert_fail("i64 != 0", "init_ctx.c", 174, __PRETTY_FUNCTION__); }));
    i64 <<= 1;
    ((void)(sizeof((__assert_single_arg(i64 == 0)))), __c_stmt_expr({ if (i64 == 0) { } else __assert_fail("i64 == 0", "init_ctx.c", 176, __PRETTY_FUNCTION__); }));
  }
  retval = krb5int_initialize_library();
  if (retval)
    return retval;
  *context_out = ((void *)0);
  ctx = calloc(1, (sizeof(struct _krb5_context)));
  if (!ctx)
    return 12;
  ctx->magic = (-1760647388L);
  ctx->profile_secure = (flags & 1) != 0;
  retval = k5_os_init_context(ctx, profile, flags);
  if (retval)
    goto cleanup;
  ctx->trace_callback = ((void *)0);
  if (!ctx->profile_secure)
    k5_init_trace(ctx);
  retval = get_boolean(ctx, "allow_weak_crypto", 0, &tmp);
  if (retval)
    goto cleanup;
  ctx->allow_weak_crypto = tmp;
  retval = get_boolean(ctx, "allow_des3", 0, &tmp);
  if (retval)
    goto cleanup;
  ctx->allow_des3 = tmp;
  retval = get_boolean(ctx, "allow_rc4", 0, &tmp);
  if (retval)
    goto cleanup;
  ctx->allow_rc4 = tmp;
  retval = get_boolean(ctx, "ignore_acceptor_hostname", 0, &tmp);
  if (retval)
    goto cleanup;
  ctx->ignore_acceptor_hostname = tmp;
  retval = get_boolean(ctx, "enforce_ok_as_delegate", 0, &tmp);
  if (retval)
    goto cleanup;
  ctx->enforce_ok_as_delegate = tmp;
  retval = get_tristate(ctx, "dns_canonicalize_hostname", "fallback", CANONHOST_FALLBACK, 1, &tmp);
  if (retval)
    goto cleanup;
  ctx->dns_canonicalize_hostname = tmp;
  ctx->default_realm = 0;
  get_integer(ctx, "clockskew", 300, &tmp);
  ctx->clockskew = tmp;
  retval = profile_get_string(ctx->profile, "libdefaults", "request_timeout", ((void *)0), ((void *)0), &timeout_str);
  if (retval)
    goto cleanup;
  if (timeout_str != ((void *)0)) {
    retval = krb5_string_to_deltat(timeout_str, &ctx->req_timeout);
    if (retval)
      goto cleanup;
  }
  get_integer(ctx, "kdc_default_options", 16, &tmp);
  ctx->kdc_default_options = tmp;
  get_integer(ctx, "kdc_timesync", 1, &tmp);
  ctx->library_options = tmp ? 1 : 0;
  retval = profile_get_string(ctx->profile, "libdefaults", "plugin_base_dir", 0, "/usr/local/lib/krb5/plugins", &plugin_dir);
  if (!retval)
    retval = k5_expand_path_tokens(ctx, plugin_dir, &ctx->plugin_base_dir);
  if (retval) {
    do {
      if (ctx->trace_callback != ((void *)0))
        krb5int_trace(ctx, "Bad value of {str} from [{str}] in conf file: {kerr}", "plugin_base_dir", "libdefaults", retval);
    } while (0);
    goto cleanup;
  }
  get_integer(ctx, "ccache_type", 4, &tmp);
  ctx->fcc_default_format = tmp + 1280;
  ctx->prompt_types = 0;
  ctx->use_conf_ktypes = 0;
  ctx->udp_pref_limit = -1;
  (void)profile_get_string(ctx->profile, "libdefaults", "err_fmt", ((void *)0), ((void *)0), &ctx->err_fmt);
  *context_out = ctx;
  ctx = ((void *)0);
  cleanup:
  profile_release_string(plugin_dir);
  profile_release_string(timeout_str);
  krb5_free_context(ctx);
  return retval;
}

c_fn void krb5_free_context(krb5_context ctx) {
  if (ctx == ((void *)0))
    return;
  k5_os_free_context(ctx);
  free(ctx->tgs_etypes);
  ctx->tgs_etypes = ((void *)0);
  free(ctx->default_realm);
  ctx->default_realm = 0;
  krb5_clear_error_message(ctx);
  free(ctx->err_fmt);
  if (ctx->trace_callback)
    ctx->trace_callback(ctx, ((void *)0), ctx->trace_callback_data);
  k5_ccselect_free_context(ctx);
  k5_hostrealm_free_context(ctx);
  k5_localauth_free_context(ctx);
  k5_plugin_free_context(ctx);
  free(ctx->plugin_base_dir);
  free(ctx->tls);
  ctx->magic = 0;
  free(ctx);
}

c_fn krb5_error_code krb5_set_default_tgs_enctypes(krb5_context context, const krb5_enctype * etypes) {
  krb5_error_code code;
  krb5_enctype * list;
  size_t src;
  size_t dst;
  if (etypes) {
    if (etypes[0] == 0)
      return 22;
    code = k5_copy_etypes(etypes, &list);
    if (code)
      return code;
    for (src = dst = 0; list[src]; src++) {
      if (!krb5_c_valid_enctype(list[src]))
        continue;
      if (!context->allow_weak_crypto && krb5int_c_weak_enctype(list[src]))
        continue;
      list[dst++] = list[src];
    }
    list[dst] = 0;
    if (dst == 0) {
      free(list);
      return (-1765328147L);
    }
  } else {
    list = ((void *)0);
  }
  free(context->tgs_etypes);
  context->tgs_etypes = list;
  return 0;
}

c_proto krb5_error_code krb5_set_default_tgs_ktypes(krb5_context context, const krb5_enctype * etypes);

c_fn krb5_error_code krb5_set_default_tgs_ktypes(krb5_context context, const krb5_enctype * etypes) {
  return krb5_set_default_tgs_enctypes(context, etypes);
}

c_fn static void mod_list(krb5_enctype etype, krb5_boolean add, krb5_boolean allow_weak, krb5_enctype * * list_ptr) {
  size_t i;
  krb5_enctype * list = *list_ptr;
  if (list == ((void *)0) || (!allow_weak && krb5int_c_weak_enctype(etype)))
    return;
  if (add) {
    for (i = 0; list[i] != 0; i++) {
      if (list[i] == etype)
        return;
    }
    list = realloc(list, (i + 2) * (sizeof(krb5_enctype)));
    if (list != ((void *)0)) {
      list[i] = etype;
      list[i + 1] = 0;
    }
  } else {
    for (i = 0; list[i] != 0; i++) {
      if (list[i] != etype)
        continue;
      for (; list[i + 1] != 0; i++)
        list[i] = list[i + 1];
      list[i] = 0;
      list = realloc(list, (i + 1) * (sizeof(krb5_enctype)));
      break;
    }
  }
  if (list == ((void *)0))
    free(*list_ptr);
  *list_ptr = list;
}

c_fn krb5_error_code krb5int_parse_enctype_list(krb5_context context, const char * profkey, char * profstr, krb5_enctype * default_list, krb5_enctype * * result) {
  char * token;
  char * delim = " \x09\x0d\x0a,";
  char * save = ((void *)0);
  krb5_boolean sel;
  krb5_boolean weak = context->allow_weak_crypto;
  krb5_enctype etype;
  krb5_enctype * list;
  unsigned int i;
  *result = ((void *)0);
  list = malloc((sizeof(krb5_enctype)));
  if (list != ((void *)0))
    list[0] = 0;
  for (token = strtok_r(profstr, delim, &save); token; token = strtok_r(((void *)0), delim, &save)) {
    sel = 1;
    if (*token == '+' || *token == '-')
      sel = (*token++ == '+');
    if (strcasecmp(token, "DEFAULT") == 0) {
      for (i = 0; default_list[i]; i++)
        mod_list(default_list[i], sel, weak, &list);
    } else
      if (strcasecmp(token, "des3") == 0) {
        mod_list(16, sel, weak, &list);
      } else
        if (strcasecmp(token, "aes") == 0) {
          mod_list(18, sel, weak, &list);
          mod_list(17, sel, weak, &list);
          mod_list(20, sel, weak, &list);
          mod_list(19, sel, weak, &list);
        } else
          if (strcasecmp(token, "rc4") == 0) {
            mod_list(23, sel, weak, &list);
          } else
            if (strcasecmp(token, "camellia") == 0) {
              mod_list(26, sel, weak, &list);
              mod_list(25, sel, weak, &list);
            } else
              if (krb5_string_to_enctype(token, &etype) == 0) {
                mod_list(etype, sel, weak, &list);
              } else {
                do {
                  if (context->trace_callback != ((void *)0))
                    krb5int_trace(context, "Unrecognized enctype name in {str}: {str}", profkey, token);
                } while (0);
              }
  }
  if (list == ((void *)0))
    return 12;
  if (list[0] == 0) {
    free(list);
    return (-1765328147L);
  }
  *result = list;
  return 0;
}

c_fn krb5_error_code krb5_get_default_in_tkt_ktypes(krb5_context context, krb5_enctype * * ktypes) {
  krb5_error_code ret;
  char * profstr = ((void *)0);
  const char * profkey;
  *ktypes = ((void *)0);
  profkey = "default_tkt_enctypes";
  ret = profile_get_string(context->profile, "libdefaults", profkey, ((void *)0), ((void *)0), &profstr);
  if (ret)
    return ret;
  if (profstr == ((void *)0)) {
    profkey = "permitted_enctypes";
    ret = profile_get_string(context->profile, "libdefaults", profkey, ((void *)0), "DEFAULT", &profstr);
    if (ret)
      return ret;
  }
  ret = krb5int_parse_enctype_list(context, profkey, profstr, default_enctype_list, ktypes);
  profile_release_string(profstr);
  return ret;
}

c_fn void krb5_free_enctypes(krb5_context context, krb5_enctype * val) {
  free(val);
}

c_fn krb5_error_code krb5_get_tgs_ktypes(krb5_context context, krb5_const_principal princ, krb5_enctype * * ktypes) {
  krb5_error_code ret;
  char * profstr = ((void *)0);
  const char * profkey;
  *ktypes = ((void *)0);
  if (!context->use_conf_ktypes && context->tgs_etypes != ((void *)0))
    return k5_copy_etypes(context->tgs_etypes, ktypes);
  profkey = "default_tgs_enctypes";
  ret = profile_get_string(context->profile, "libdefaults", profkey, ((void *)0), ((void *)0), &profstr);
  if (ret)
    return ret;
  if (profstr == ((void *)0)) {
    profkey = "permitted_enctypes";
    ret = profile_get_string(context->profile, "libdefaults", profkey, ((void *)0), "DEFAULT", &profstr);
    if (ret)
      return ret;
  }
  ret = krb5int_parse_enctype_list(context, profkey, profstr, default_enctype_list, ktypes);
  profile_release_string(profstr);
  return ret;
}

c_fn krb5_error_code krb5_get_permitted_enctypes(krb5_context context, krb5_enctype * * ktypes) {
  krb5_error_code ret;
  char * profstr = ((void *)0);
  const char * profkey;
  *ktypes = ((void *)0);
  if (context->tgs_etypes != ((void *)0))
    return k5_copy_etypes(context->tgs_etypes, ktypes);
  profkey = "permitted_enctypes";
  ret = profile_get_string(context->profile, "libdefaults", profkey, ((void *)0), "DEFAULT", &profstr);
  if (ret)
    return ret;
  ret = krb5int_parse_enctype_list(context, profkey, profstr, default_enctype_list, ktypes);
  profile_release_string(profstr);
  return ret;
}

c_fn krb5_boolean krb5_is_permitted_enctype(krb5_context context, krb5_enctype etype) {
  krb5_enctype * list;
  krb5_boolean ret;
  if (krb5_get_permitted_enctypes(context, &list))
    return 0;
  ret = k5_etypes_contains(list, etype);
  krb5_free_enctypes(context, list);
  return ret;
}

c_tu_end sourceTU

end Krb5.LibKrb5Krb.InitCtx
