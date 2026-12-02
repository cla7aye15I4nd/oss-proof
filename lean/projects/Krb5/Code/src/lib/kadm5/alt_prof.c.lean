import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibKadm5.AltProf

open C99

c_tu_begin sourceTU "src/lib/kadm5/alt_prof.c"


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

c_pp "extern char * strdup(const char *) __attribute__((nothrow, malloc, nonnull(1)));"
c_proto extern char * strdup(const char * __s);

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

c_pp "extern unsigned long strcspn(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern unsigned long strcspn(const char * __s, const char * __reject);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_pp "extern char * strerror(int) __attribute__((nothrow));"
c_proto extern char * strerror(int __errnum);

c_pp "extern int strcasecmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcasecmp(const char * __s1, const char * __s2);

c_pp "extern void explicit_bzero(void *, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void explicit_bzero(void * __s, size_t __n);

c_pp "extern size_t strlcpy(char *restrict, const char *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern size_t strlcpy(char * __dest, const char * __src, size_t __n);

c_pp "extern size_t strlcat(char *restrict, const char *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern size_t strlcat(char * __dest, const char * __src, size_t __n);

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_pp "extern int atoi(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern int atoi(const char * __nptr);

c_pp "extern long strtol(const char *restrict, char **restrict, int) __attribute__((nothrow, nonnull(1)));"
c_proto extern long strtol(const char * __nptr, char * * __endptr, int __base);

c_pp "extern long strtol(const char *restrict, char **restrict, int) __asm__(\"__isoc23_strtol\") __attribute__((nonnull(1), nothrow, nonnull(1)));"

c_pp "extern inline int atoi(const char *) __attribute__((pure, nonnull(1), gnu_inline, nothrow));"
c_pp "extern inline __attribute__((gnu_inline)) int atoi(const char * __nptr) {"
c_pp "  return (int)strtol(__nptr, (char * *)((void *)0), 10);"
c_pp "}"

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

c_pp "extern int snprintf(char *restrict, size_t, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int snprintf(char * __s, size_t __maxlen, const char * __format, ...);

c_pp "extern int asprintf(char **restrict, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int asprintf(char * * __ptr, const char * __fmt, ...);

c_pp "extern int sscanf(const char *restrict, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int sscanf(const char * __s, const char * __format, ...);

c_pp "extern int sscanf(const char *restrict, const char *restrict, ...) __asm__(\"__isoc23_sscanf\") __attribute__((nothrow));"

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

c_fwd struct _profile_t;

c_typedef uint8_t krb5_octet;

c_typedef int32_t krb5_int32;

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

c_typedef void * krb5_pointer;

c_fwd struct _krb5_context;

c_typedef struct _krb5_context * krb5_context;

c_struct _krb5_authdata {
  krb5_magic magic;
  krb5_authdatatype ad_type;
  unsigned int length;
  krb5_octet * contents;
};

c_typedef struct _krb5_authdata krb5_authdata;

c_proto void krb5_free_string(krb5_context context, char * val);

c_proto krb5_error_code krb5_get_default_realm(krb5_context context, char * * lrealm);

c_proto krb5_error_code krb5_expand_hostname(krb5_context context, const char * host, char * * canonhost_out);

c_proto krb5_error_code krb5_string_to_enctype(char * string, krb5_enctype * enctypep);

c_proto krb5_error_code krb5_string_to_timestamp(char * string, krb5_timestamp * timestampp);

c_proto krb5_error_code krb5_string_to_deltat(char * string, krb5_deltat * deltatp);

c_typedef krb5_int32 krb5_prompt_type;

c_struct _krb5_trace_info {
  const char * message;
};

c_typedef struct _krb5_trace_info krb5_trace_info;

c_typedef void (*krb5_trace_callback)(krb5_context, const krb5_trace_info *, void *);

c_typedef krb5_error_code (*krb5_pre_send_fn)(krb5_context, void *, const krb5_data *, const krb5_data *, krb5_data * *, krb5_data * *);

c_typedef krb5_error_code (*krb5_post_recv_fn)(krb5_context, void *, krb5_error_code, const krb5_data *, const krb5_data *, const krb5_data *, krb5_data * *);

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

c_typedef int bool_t;

c_struct __krb5_key_salt_tuple {
  krb5_enctype ks_enctype;
  krb5_int32 ks_salttype;
};

c_typedef struct __krb5_key_salt_tuple krb5_key_salt_tuple;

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

c_proto krb5_error_code kadm5_get_config_params(krb5_context context, int use_kdc_config, kadm5_config_params * params_in, kadm5_config_params * params_out);

c_proto krb5_error_code kadm5_free_config_params(krb5_context context, kadm5_config_params * params);

c_proto krb5_error_code kadm5_get_admin_service_name(krb5_context arg0, char * arg1, char * arg2, size_t arg3);

c_proto krb5_error_code krb5_aprof_getvals(krb5_pointer arg0, const char * * arg1, char * * * arg2);

c_proto krb5_error_code krb5_aprof_get_boolean(krb5_pointer arg0, const char * * arg1, int arg2, krb5_boolean * arg3);

c_proto krb5_error_code krb5_aprof_get_deltat(krb5_pointer arg0, const char * * arg1, krb5_boolean arg2, krb5_deltat * arg3);

c_proto krb5_error_code krb5_aprof_get_string(krb5_pointer arg0, const char * * arg1, krb5_boolean arg2, char * * arg3);

c_proto krb5_error_code krb5_aprof_get_string_all(krb5_pointer arg0, const char * * arg1, char * * arg2);

c_proto krb5_error_code krb5_aprof_get_int32(krb5_pointer arg0, const char * * arg1, krb5_boolean arg2, krb5_int32 * arg3);

c_proto krb5_error_code krb5_flagspec_to_mask(const char * arg0, krb5_flags * arg1, krb5_flags * arg2);

c_proto krb5_error_code krb5_string_to_keysalts(const char * arg0, const char * arg1, const char * arg2, krb5_boolean arg3, krb5_key_salt_tuple * * arg4, krb5_int32 * arg5);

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

c_enum iprop_role { IPROP_NULL = 0, IPROP_PRIMARY = 1, IPROP_REPLICA = 2 };

c_typedef enum iprop_role iprop_role;

c_typedef uint32_t kdb_sno_t;

c_struct kdbe_time_t {
  uint32_t seconds;
  uint32_t useconds;
};

c_typedef struct kdbe_time_t kdbe_time_t;

c_struct kdb_hlog {
  uint32_t kdb_hmagic;
  uint16_t db_version_num;
  uint32_t kdb_num;
  kdbe_time_t kdb_first_time;
  kdbe_time_t kdb_last_time;
  kdb_sno_t kdb_first_sno;
  kdb_sno_t kdb_last_sno;
  uint16_t kdb_state;
  uint16_t kdb_block;
};

c_typedef struct kdb_hlog kdb_hlog_t;

c_struct kdb_ent_header {
  uint32_t kdb_umagic;
  kdb_sno_t kdb_entry_sno;
  kdbe_time_t kdb_time;
  bool_t kdb_commit;
  uint32_t kdb_entry_size;
  uint8_t entry_data[4];
};

c_typedef struct kdb_ent_header kdb_ent_header_t;

c_struct _kdb_log_context {
  iprop_role iproprole;
  kdb_hlog_t * ulog;
  uint32_t ulogentries;
  int ulogfd;
};

c_fn static inline uint8_t * ulog_record_ptr(kdb_hlog_t * ulog, size_t i, size_t bsize) {
  return (uint8_t *)ulog + (sizeof((*ulog))) + i * bsize;
}

c_fn static inline kdb_ent_header_t * ulog_index(kdb_hlog_t * ulog, size_t i) {
  return (void *)ulog_record_ptr(ulog, i, ulog->kdb_block);
}

c_fn static krb5_key_salt_tuple * copy_key_salt_tuple(krb5_key_salt_tuple * ksalt, krb5_int32 len) {
  krb5_key_salt_tuple * knew;
  knew = calloc(len, (sizeof(krb5_key_salt_tuple)));
  if (knew == ((void *)0))
    return ((void *)0);
  memcpy(knew, ksalt, len * (sizeof(krb5_key_salt_tuple)));
  return knew;
}

c_fn krb5_error_code krb5_aprof_getvals(krb5_pointer acontext, const char * * hierarchy, char * * * retdata) {
  return profile_get_values(acontext, hierarchy, retdata);
}

c_fn static krb5_error_code string_to_boolean(const char * string, krb5_boolean * out) {
  static const char *const yes[6] = { "y", "yes", "true", "t", "1", "on" };
  static const char *const no[7] = { "n", "no", "false", "f", "nil", "0", "off" };
  unsigned int i;
  for (i = 0; i < (sizeof((yes))) / (sizeof((yes[0]))); i++) {
    if (!strcasecmp(string, yes[i])) {
      *out = 1;
      return 0;
    }
  }
  for (i = 0; i < (sizeof((no))) / (sizeof((no[0]))); i++) {
    if (!strcasecmp(string, no[i])) {
      *out = 0;
      return 0;
    }
  }
  return (-1429577700L);
}

c_fn krb5_error_code krb5_aprof_get_boolean(krb5_pointer acontext, const char * * hierarchy, int uselast, krb5_boolean * retdata) {
  krb5_error_code ret;
  char * * values;
  char * valp;
  int idx;
  krb5_boolean val;
  ret = krb5_aprof_getvals(acontext, hierarchy, &values);
  if (ret)
    return ret;
  idx = 0;
  if (uselast) {
    while (values[idx] != ((void *)0))
      idx++;
    idx.-;
  }
  valp = values[idx];
  ret = string_to_boolean(valp, &val);
  profile_free_list(values);
  if (ret)
    return ret;
  *retdata = val;
  return 0;
}

c_fn krb5_error_code krb5_aprof_get_deltat(krb5_pointer acontext, const char * * hierarchy, krb5_boolean uselast, krb5_deltat * deltatp) {
  krb5_error_code ret;
  char * * values;
  char * valp;
  int idx;
  ret = krb5_aprof_getvals(acontext, hierarchy, &values);
  if (ret)
    return ret;
  idx = 0;
  if (uselast) {
    for (idx = 0; values[idx] != ((void *)0); idx++)
      ;
    idx.-;
  }
  valp = values[idx];
  ret = krb5_string_to_deltat(valp, deltatp);
  profile_free_list(values);
  return ret;
}

c_fn krb5_error_code krb5_aprof_get_string(krb5_pointer acontext, const char * * hierarchy, krb5_boolean uselast, char * * stringp) {
  krb5_error_code ret;
  char * * values;
  int lastidx;
  ret = krb5_aprof_getvals(acontext, hierarchy, &values);
  if (ret)
    return ret;
  for (lastidx = 0; values[lastidx] != ((void *)0); lastidx++)
    ;
  lastidx.-;
  if (uselast) {
    *stringp = values[lastidx];
    values[lastidx] = ((void *)0);
  } else {
    *stringp = values[0];
    values[0] = values[lastidx];
    values[lastidx] = ((void *)0);
  }
  profile_free_list(values);
  return 0;
}

c_fn krb5_error_code krb5_aprof_get_string_all(krb5_pointer acontext, const char * * hierarchy, char * * stringp) {
  krb5_error_code ret;
  char * * values;
  int idx = 0;
  size_t buf_size = 0;
  ret = krb5_aprof_getvals(acontext, hierarchy, &values);
  if (ret)
    return ret;
  buf_size = strlen(values[0]) + 3;
  for (idx = 1; values[idx] != ((void *)0); idx++)
    buf_size += strlen(values[idx]) + 3;
  *stringp = calloc(1, buf_size);
  if (*stringp == ((void *)0)) {
    profile_free_list(values);
    return 12;
  }
  strlcpy(*stringp, values[0], buf_size);
  for (idx = 1; values[idx] != ((void *)0); idx++) {
    strlcat(*stringp, " ", buf_size);
    strlcat(*stringp, values[idx], buf_size);
  }
  profile_free_list(values);
  return 0;
}

c_fn krb5_error_code krb5_aprof_get_int32(krb5_pointer acontext, const char * * hierarchy, krb5_boolean uselast, krb5_int32 * intp) {
  krb5_error_code ret;
  char * * values;
  int idx;
  ret = krb5_aprof_getvals(acontext, hierarchy, &values);
  if (ret)
    return ret;
  idx = 0;
  if (uselast) {
    for (idx = 0; values[idx] != ((void *)0); idx++)
      ;
    idx.-;
  }
  if (sscanf(values[idx], "%d", intp) != 1)
    ret = 22;
  profile_free_list(values);
  return ret;
}

c_fn static int get_string_param(char * * param_out, char * param_in, long * mask_out, long mask_in, long mask_bit, krb5_pointer aprofile, const char * * hierarchy, const char * config_name, const char * default_value) {
  char * svalue;
  hierarchy[2] = config_name;
  if (mask_in & mask_bit) {
    *param_out = strdup(param_in);
    if (*param_out)
      *mask_out |= mask_bit;
    return 1;
  } else
    if (aprofile != ((void *)0) && !krb5_aprof_get_string(aprofile, hierarchy, 1, &svalue)) {
      *param_out = svalue;
      *mask_out |= mask_bit;
      return 1;
    } else
      if (default_value) {
        *param_out = strdup(default_value);
        if (*param_out)
          *mask_out |= mask_bit;
        return 1;
      } else {
        return 0;
      }
}

c_fn static void get_port_param(int * param_out, int param_in, long * mask_out, long mask_in, long mask_bit, krb5_pointer aprofile, const char * * hierarchy, const char * config_name, int default_value) {
  krb5_int32 ivalue;
  if (*mask_out & mask_bit)
    return;
  hierarchy[2] = config_name;
  if (mask_in & mask_bit) {
    *mask_out |= mask_bit;
    *param_out = param_in;
  } else
    if (aprofile != ((void *)0) && !krb5_aprof_get_int32(aprofile, hierarchy, 1, &ivalue)) {
      *param_out = ivalue;
      *mask_out |= mask_bit;
    } else
      if (default_value) {
        *param_out = default_value;
        *mask_out |= mask_bit;
      }
}

c_fn static void get_deltat_param(krb5_deltat * param_out, krb5_deltat param_in, long * mask_out, long mask_in, long mask_bit, krb5_pointer aprofile, const char * * hierarchy, const char * config_name, krb5_deltat default_value) {
  krb5_deltat dtvalue;
  hierarchy[2] = config_name;
  if (mask_in & mask_bit) {
    *mask_out |= mask_bit;
    *param_out = param_in;
  } else
    if (aprofile && !krb5_aprof_get_deltat(aprofile, hierarchy, 1, &dtvalue)) {
      *param_out = dtvalue;
      *mask_out |= mask_bit;
    } else {
      *param_out = default_value;
      *mask_out |= mask_bit;
    }
}

c_fn static void parse_admin_server_port(char * server, int * port, long * mask) {
  char * end;
  char * portstr;
  if (*server == '[' && (end = strchr(server + 1, ']')) != ((void *)0)) {
    portstr = (*(end + 1) == ':') ? end + 2 : ((void *)0);
    memmove(server, server + 1, end - (server + 1));
    *(end - 1) = '\x00';
  } else {
    end = server + strcspn(server, ":");
    portstr = (*end == ':') ? end + 1 : ((void *)0);
    *end = '\x00';
  }
  if (portstr) {
    *port = atoi(portstr);
    *mask |= 16384;
  }
}

c_fn krb5_error_code kadm5_get_config_params(krb5_context context, int use_kdc_config, kadm5_config_params * params_in, kadm5_config_params * params_out) {
  char * lrealm;
  char * svalue;
  char * sp;
  char * ep;
  char * tp;
  krb5_pointer aprofile = context->profile;
  const char * hierarchy[4];
  krb5_int32 ivalue;
  kadm5_config_params params;
  kadm5_config_params empty_params;
  krb5_boolean bvalue;
  krb5_error_code ret = 0;
  memset(&params, 0, (sizeof((params))));
  memset(&empty_params, 0, (sizeof((empty_params))));
  if (params_in == ((void *)0))
    params_in = &empty_params;
  if (params_in->mask & 1) {
    lrealm = params.realm = strdup(params_in->realm);
    if (params.realm == ((void *)0)) {
      ret = 12;
      goto cleanup;
    }
    params.mask |= 1;
  } else {
    ret = krb5_get_default_realm(context, &lrealm);
    if (ret)
      goto cleanup;
    params.realm = lrealm;
    params.mask |= 1;
  }
  if (params_in->mask & 536870912) {
    params.kvno = params_in->kvno;
    params.mask |= 536870912;
  }
  hierarchy[0] = "realms";
  hierarchy[1] = lrealm;
  hierarchy[3] = ((void *)0);
  get_string_param(&params.admin_server, params_in->admin_server, &params.mask, params_in->mask, 65536, aprofile, hierarchy, "admin_server", ((void *)0));
  if (params.mask & 65536) {
    parse_admin_server_port(params.admin_server, &params.kadmind_port, &params.mask);
  }
  get_string_param(&params.dbname, params_in->dbname, &params.mask, params_in->mask, 2, aprofile, hierarchy, "database_name", "/usr/local/var/krb5kdc/principal");
  get_string_param(&params.acl_file, params_in->acl_file, &params.mask, params_in->mask, 8192, aprofile, hierarchy, "acl_file", "/usr/local/var/krb5kdc/kadm5.acl");
  get_string_param(&params.dict_file, params_in->dict_file, &params.mask, params_in->mask, 131072, aprofile, hierarchy, "dict_file", ((void *)0));
  get_string_param(&params.kadmind_listen, params_in->kadmind_listen, &params.mask, params_in->mask, 4096, aprofile, hierarchy, "kadmind_listen", ((void *)0));
  get_string_param(&params.kpasswd_listen, params_in->kpasswd_listen, &params.mask, params_in->mask, 8388608, aprofile, hierarchy, "kpasswd_listen", ((void *)0));
  get_string_param(&params.iprop_listen, params_in->iprop_listen, &params.mask, params_in->mask, 2147483648U, aprofile, hierarchy, "iprop_listen", ((void *)0));
  get_port_param(&params.kadmind_port, params_in->kadmind_port, &params.mask, params_in->mask, 16384, aprofile, hierarchy, "kadmind_port", 749);
  get_port_param(&params.kpasswd_port, params_in->kpasswd_port, &params.mask, params_in->mask, 524288, aprofile, hierarchy, "kpasswd_port", 464);
  get_string_param(&params.mkey_name, params_in->mkey_name, &params.mask, params_in->mask, 4, aprofile, hierarchy, "master_key_name", ((void *)0));
  hierarchy[2] = "master_key_type";
  if (params_in->mask & 512) {
    params.mask |= 512;
    params.enctype = params_in->enctype;
  } else
    if (aprofile != ((void *)0) && !krb5_aprof_get_string(aprofile, hierarchy, 1, &svalue)) {
      if (!krb5_string_to_enctype(svalue, &params.enctype)) {
        params.mask |= 512;
        free(svalue);
      }
    } else {
      params.mask |= 512;
      params.enctype = 18;
    }
  if (params_in->mask & 262144) {
    params.mask |= 262144;
    params.mkey_from_kbd = params_in->mkey_from_kbd;
  }
  get_string_param(&params.stash_file, params_in->stash_file, &params.mask, params_in->mask, 256, aprofile, hierarchy, "key_stash_file", ((void *)0));
  get_deltat_param(&params.max_life, params_in->max_life, &params.mask, params_in->mask, 8, aprofile, hierarchy, "max_life", 24 * 60 * 60);
  get_deltat_param(&params.max_rlife, params_in->max_rlife, &params.mask, params_in->mask, 16, aprofile, hierarchy, "max_renewable_life", 0);
  hierarchy[2] = "default_principal_expiration";
  if (params_in->mask & 32) {
    params.mask |= 32;
    params.expiration = params_in->expiration;
  } else
    if (aprofile && !krb5_aprof_get_string(aprofile, hierarchy, 1, &svalue)) {
      if (!krb5_string_to_timestamp(svalue, &params.expiration)) {
        params.mask |= 32;
        free(svalue);
      }
    } else {
      params.mask |= 32;
      params.expiration = 0;
    }
  hierarchy[2] = "default_principal_flags";
  if (params_in->mask & 64) {
    params.mask |= 64;
    params.flags = params_in->flags;
  } else
    if (aprofile != ((void *)0) && !krb5_aprof_get_string(aprofile, hierarchy, 1, &svalue)) {
      sp = svalue;
      params.flags = 0;
      while (sp != ((void *)0)) {
        if ((ep = strchr(sp, ',')) != ((void *)0) || (ep = strchr(sp, ' ')) != ((void *)0) || (ep = strchr(sp, '\x09')) != ((void *)0)) {
          tp = ep - 1;
          while (((*__ctype_b_loc())[(int)(((unsigned char)*tp))] & (unsigned short)_ISspace) && tp > sp) {
            *tp = '\x00';
            tp.-;
          }
          *ep = '\x00';
          ep++;
          while (((*__ctype_b_loc())[(int)(((unsigned char)*ep))] & (unsigned short)_ISspace) && *ep != '\x00')
            ep++;
        }
        if (krb5_flagspec_to_mask(sp, &params.flags, &params.flags))
          break;
        sp = ep;
      }
      if (sp == ((void *)0))
        params.mask |= 64;
      free(svalue);
    } else {
      params.mask |= 64;
      params.flags = 0;
    }
  hierarchy[2] = "supported_enctypes";
  if (params_in->mask & 32768) {
    if (params_in->keysalts) {
      params.keysalts = copy_key_salt_tuple(params_in->keysalts, params_in->num_keysalts);
      if (params.keysalts) {
        params.mask |= 32768;
        params.num_keysalts = params_in->num_keysalts;
      }
    } else {
      params.mask |= 32768;
      params.keysalts = ((void *)0);
      params.num_keysalts = params_in->num_keysalts;
    }
  } else {
    svalue = ((void *)0);
    if (aprofile != ((void *)0))
      krb5_aprof_get_string(aprofile, hierarchy, 1, &svalue);
    if (svalue == ((void *)0))
      svalue = strdup("aes256-cts-hmac-sha1-96:normal aes128-cts-hmac-sha1-96:normal");
    if (svalue == ((void *)0)) {
      ret = 12;
      goto cleanup;
    }
    params.keysalts = ((void *)0);
    params.num_keysalts = 0;
    krb5_string_to_keysalts(svalue, ((void *)0), ((void *)0), 0, &params.keysalts, &params.num_keysalts);
    if (params.num_keysalts)
      params.mask |= 32768;
    free(svalue);
  }
  hierarchy[2] = "iprop_enable";
  params.iprop_enabled = 0;
  params.mask |= 16777216;
  if (params_in->mask & 16777216) {
    params.mask |= 16777216;
    params.iprop_enabled = params_in->iprop_enabled;
  } else {
    if (aprofile && !krb5_aprof_get_boolean(aprofile, hierarchy, 1, &bvalue)) {
      params.iprop_enabled = bvalue;
      params.mask |= 16777216;
    }
  }
  if (!get_string_param(&params.iprop_logfile, params_in->iprop_logfile, &params.mask, params_in->mask, 134217728, aprofile, hierarchy, "iprop_logfile", ((void *)0))) {
    if (params.mask & 2) {
      if (asprintf(&params.iprop_logfile, "%s.ulog", params.dbname) >= 0)
        params.mask |= 134217728;
    }
  }
  get_port_param(&params.iprop_port, params_in->iprop_port, &params.mask, params_in->mask, 268435456, aprofile, hierarchy, "iprop_port", 0);
  get_deltat_param(&params.iprop_resync_timeout, params_in->iprop_resync_timeout, &params.mask, params_in->mask, 1073741824, aprofile, hierarchy, "iprop_resync_timeout", 60 * 5);
  if (params_in->mask & 33554432) {
    params.mask |= 33554432;
    params.iprop_ulogsize = params_in->iprop_ulogsize;
  } else {
    params.iprop_ulogsize = 0;
    hierarchy[2] = "iprop_ulogsize";
    if (aprofile != ((void *)0) && !krb5_aprof_get_int32(aprofile, hierarchy, 1, &ivalue) && ivalue > 0)
      params.iprop_ulogsize = ivalue;
    hierarchy[2] = "iprop_master_ulogsize";
    if (params.iprop_ulogsize == 0 && aprofile != ((void *)0) && !krb5_aprof_get_int32(aprofile, hierarchy, 1, &ivalue) && ivalue > 0)
      params.iprop_ulogsize = ivalue;
    if (params.iprop_ulogsize == 0)
      params.iprop_ulogsize = 1000;
  }
  params.mask |= 33554432;
  get_deltat_param(&params.iprop_poll_time, params_in->iprop_poll_time, &params.mask, params_in->mask, 67108864, aprofile, hierarchy, "iprop_replica_poll", -1);
  if (params.iprop_poll_time == -1) {
    get_deltat_param(&params.iprop_poll_time, params_in->iprop_poll_time, &params.mask, params_in->mask, 67108864, aprofile, hierarchy, "iprop_slave_poll", 2 * 60);
  }
  *params_out = params;
  cleanup:
  if (ret) {
    kadm5_free_config_params(context, &params);
    params_out->mask = 0;
  }
  return ret;
}

c_fn krb5_error_code kadm5_free_config_params(krb5_context context, kadm5_config_params * params) {
  if (params == ((void *)0))
    return 0;
  free(params->dbname);
  free(params->mkey_name);
  free(params->stash_file);
  free(params->keysalts);
  free(params->admin_server);
  free(params->dict_file);
  free(params->acl_file);
  free(params->realm);
  free(params->iprop_logfile);
  free(params->iprop_listen);
  free(params->kadmind_listen);
  free(params->kpasswd_listen);
  return 0;
}

c_fn krb5_error_code kadm5_get_admin_service_name(krb5_context ctx, char * realm_in, char * admin_name, size_t maxlen) {
  krb5_error_code ret;
  kadm5_config_params params_in;
  kadm5_config_params params_out;
  char * canonhost = ((void *)0);
  memset(&params_in, 0, (sizeof((params_in))));
  memset(&params_out, 0, (sizeof((params_out))));
  params_in.mask |= 1;
  params_in.realm = realm_in;
  ret = kadm5_get_config_params(ctx, 0, &params_in, &params_out);
  if (ret)
    return ret;
  if (!(params_out.mask & 65536)) {
    ret = (43787574L);
    goto err_params;
  }
  ret = krb5_expand_hostname(ctx, params_out.admin_server, &canonhost);
  if (ret)
    goto err_params;
  if (strlen(canonhost) + (sizeof(("kadmin/"))) > maxlen) {
    ret = 12;
    goto err_params;
  }
  snprintf(admin_name, maxlen, "kadmin/%s", canonhost);
  err_params:
  krb5_free_string(ctx, canonhost);
  kadm5_free_config_params(ctx, &params_out);
  return ret;
}

c_tu_end sourceTU

end Krb5.LibKadm5.AltProf
