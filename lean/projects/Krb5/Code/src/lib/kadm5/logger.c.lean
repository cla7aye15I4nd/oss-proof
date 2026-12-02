import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibKadm5.Logger

open C99

c_tu_begin sourceTU "src/lib/kadm5/logger.c"

c_include "stdarg.h"


c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_typedef int __pid_t;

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

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_pp "extern char * strerror(int) __attribute__((nothrow));"
c_proto extern char * strerror(int __errnum);

c_pp "extern int strcasecmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcasecmp(const char * __s1, const char * __s2);

c_pp "extern int strncasecmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncasecmp(const char * __s1, const char * __s2, size_t __n);

c_pp "extern void explicit_bzero(void *, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void explicit_bzero(void * __s, size_t __n);

c_fwd struct __va_list_tag;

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

c_pp "extern int fclose(FILE *) __attribute__((nonnull(1)));"
c_proto extern int fclose(FILE * __stream);

c_proto extern int fflush(FILE * __stream);

c_pp "extern FILE * fopen(const char *restrict, const char *restrict) __attribute__((malloc));"
c_proto extern FILE * fopen(const char * __filename, const char * __modes);

c_pp "extern FILE * fdopen(int, const char *) __attribute__((nothrow, malloc));"
c_proto extern FILE * fdopen(int __fd, const char * __modes);

c_pp "extern int fprintf(FILE *restrict, const char *restrict, ...) __attribute__((nonnull(1)));"
c_proto extern int fprintf(FILE * __stream, const char * __format, ...);

c_pp "extern int snprintf(char *restrict, size_t, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int snprintf(char * __s, size_t __maxlen, const char * __format, ...);

c_pp "extern int vsnprintf(char *restrict, size_t, const char *restrict, __builtin_va_list ) __attribute__((nothrow));"
c_proto extern int vsnprintf(char * __s, size_t __maxlen, const char * __format, va_list __arg);

c_pp "extern int fileno(FILE *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int fileno(FILE * __stream);

c_struct iovec {
  void * iov_base;
  size_t iov_len;
};

c_proto extern int fcntl(int __fd, int __cmd, ...);

c_pp "extern int open(const char *, int, ...) __attribute__((nonnull(1)));"
c_proto extern int open(const char * __file, int __oflag, ...);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_typedef __socklen_t socklen_t;

c_pp "extern __pid_t getpid(void) __attribute__((nothrow));"
c_proto extern __pid_t getpid(void);

c_pp "extern int gethostname(char *, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern int gethostname(char * __name, size_t __len);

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

c_struct tm {
  int tm_sec;
  int tm_min;
  int tm_hour;
  int tm_mday;
  int tm_mon;
  int tm_year;
  int tm_wday;
  int tm_yday;
  int tm_isdst;
  long tm_gmtoff;
  const char * tm_zone;
};

c_pp "extern time_t time(time_t *) __attribute__((nothrow));"
c_proto extern time_t time(time_t * __timer);

c_pp "extern size_t strftime(char *restrict, size_t, const char *restrict, const struct tm *restrict) __attribute__((nothrow, nonnull(1, 3, 4)));"
c_proto extern size_t strftime(char * __s, size_t __maxsize, const char * __format, const struct tm * __tp);

c_pp "extern struct tm * localtime(const time_t *) __attribute__((nothrow));"
c_proto extern struct tm * localtime(const time_t * __timer);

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

c_typedef krb5_int32 krb5_prompt_type;

c_proto const char * krb5_get_error_message(krb5_context ctx, krb5_error_code code);

c_proto void krb5_free_error_message(krb5_context ctx, const char * msg);

c_struct _krb5_trace_info {
  const char * message;
};

c_typedef struct _krb5_trace_info krb5_trace_info;

c_typedef void (*krb5_trace_callback)(krb5_context, const krb5_trace_info *, void *);

c_typedef krb5_error_code (*krb5_pre_send_fn)(krb5_context, void *, const krb5_data *, const krb5_data *, krb5_data * *, krb5_data * *);

c_typedef krb5_error_code (*krb5_post_recv_fn)(krb5_context, void *, krb5_error_code, const krb5_data *, const krb5_data *, const krb5_data *, krb5_data * *);

c_typedef long errcode_t;

c_typedef void (*et_old_error_hook_func)(const char *, errcode_t, const char *, va_list);

c_proto extern const char * error_message(errcode_t arg0);

c_proto extern et_old_error_hook_func set_com_err_hook(et_old_error_hook_func arg0);

c_proto extern et_old_error_hook_func reset_com_err_hook(void);

c_typedef struct _profile_t * profile_t;

c_proto long profile_get_values(profile_t profile, const char *const * names, char * * * ret_values);

c_proto long profile_get_boolean(profile_t profile, const char * name, const char * subname, const char * subsubname, int def_val, int * ret_default);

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

c_proto void k5_buf_init_dynamic(struct k5buf * buf);

c_proto void k5_buf_add(struct k5buf * buf, const char * data);

c_proto void k5_buf_add_len(struct k5buf * buf, const void * data, size_t len);

c_proto void k5_buf_add_vfmt(struct k5buf * buf, const char * fmt, va_list ap);

c_proto char * k5_buf_cstring(struct k5buf * buf);

c_proto void * k5_buf_get_space(struct k5buf * buf, size_t len);

c_proto void k5_buf_free(struct k5buf * buf);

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

c_proto krb5_error_code krb5_klog_init(krb5_context arg0, char * arg1, char * arg2, krb5_boolean arg3);

c_proto void krb5_klog_set_context(krb5_context arg0);

c_proto void krb5_klog_close(krb5_context arg0);

c_proto int krb5_klog_syslog(int arg0, const char * arg1, ...);

c_proto void krb5_klog_reopen(krb5_context arg0);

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

c_proto extern void closelog(void);

c_proto extern void openlog(const char * __ident, int __option, int __facility);

c_proto extern void syslog(int __pri, const char * __fmt, ...);

c_fwd struct log_device;

c_fwd struct log_file;

c_fwd struct log_syslog;

c_fwd union log_union;

c_enum log_type {
  K_LOG_FILE,
  K_LOG_SYSLOG,
  K_LOG_STDERR,
  K_LOG_CONSOLE,
  K_LOG_DEVICE,
  K_LOG_NONE
};

c_struct log_file {
  FILE * lf_filep;
  char * lf_fname;
};

c_struct log_syslog {
  int ls_facility;
};

c_struct log_device {
  FILE * ld_filep;
  char * ld_devname;
};

c_union log_union {
  struct log_file log_file;
  struct log_syslog log_syslog;
  struct log_device log_device;
};

c_struct log_entry {
  enum log_type log_type;
  krb5_pointer log_2free;
  union log_union log_union;
};

c_struct log_control {
  struct log_entry * log_entries;
  int log_nentries;
  char * log_whoami;
  char * log_hostname;
  krb5_boolean log_opened;
  krb5_boolean log_debug;
};

c_global static struct log_control log_control = { (struct log_entry *)((void *)0), 0, (char *)((void *)0), (char *)((void *)0), 0, 0 };

c_global static struct log_entry def_log_entry;

c_global static krb5_context err_context;

c_proto static void klog_com_err_proc(const char * whoami, long code, const char * format, va_list ap);

c_fn static void klog_com_err_proc(const char * whoami, long code, const char * format, va_list ap) {
  struct k5buf buf;
  const char * emsg;
  const char * msg;
  if (format == ((void *)0))
    return;
  k5_buf_init_dynamic(&buf);
  if (code) {
    emsg = krb5_get_error_message(err_context, code);
    k5_buf_add(&buf, emsg);
    krb5_free_error_message(err_context, emsg);
    k5_buf_add(&buf, " - ");
  }
  k5_buf_add_vfmt(&buf, format, ap);
  msg = k5_buf_cstring(&buf);
  if (msg != ((void *)0))
    krb5_klog_syslog(code ? 3 : 6, "%s", msg);
  k5_buf_free(&buf);
}

c_struct c2lean_anon_1 {
  const char * name;
  int value;
};

c_fn krb5_error_code krb5_klog_init(krb5_context kcontext, char * ename, char * whoami, krb5_boolean do_com_err) {
  const char * logging_profent[3];
  const char * logging_defent[3];
  char * * logging_specs;
  int i;
  int ngood;
  int fd;
  int append;
  char * cp;
  char * cp2;
  char savec = '\x00';
  int error;
  int debug;
  int do_openlog;
  int log_facility;
  FILE * f = ((void *)0);
  do_openlog = 0;
  log_facility = 0;
  err_context = kcontext;
  if (!profile_get_boolean(kcontext->profile, "logging", "debug", ((void *)0), 0, &debug))
    log_control.log_debug = debug;
  logging_profent[0] = "logging";
  logging_profent[1] = ename;
  logging_profent[2] = (char *)((void *)0);
  logging_defent[0] = "logging";
  logging_defent[1] = "default";
  logging_defent[2] = (char *)((void *)0);
  logging_specs = (char * *)((void *)0);
  ngood = 0;
  log_control.log_nentries = 0;
  if (!profile_get_values(kcontext->profile, logging_profent, &logging_specs) || !profile_get_values(kcontext->profile, logging_defent, &logging_specs)) {
    for (log_control.log_nentries = 0; logging_specs[log_control.log_nentries]; log_control.log_nentries++)
      ;
    log_control.log_entries = (struct log_entry *)malloc(log_control.log_nentries * (sizeof(struct log_entry)));
    if (log_control.log_entries) {
      for (i = 0; i < log_control.log_nentries; i++) {
        log_control.log_entries[i].log_type = K_LOG_NONE;
        log_control.log_entries[i].log_2free = logging_specs[i];
        for (cp = logging_specs[i]; ((*__ctype_b_loc())[(int)(((int)*cp))] & (unsigned short)_ISspace); cp++)
          ;
        for (cp2 = &logging_specs[i][strlen(logging_specs[i]) - 1]; ((*__ctype_b_loc())[(int)(((int)*cp2))] & (unsigned short)_ISspace); cp2.-)
          ;
        cp2++;
        *cp2 = '\x00';
        if (!strncasecmp(cp, "FILE", 4)) {
          append = (cp[4] == ':') ? 1024 : 0;
          if (append || cp[4] == '=') {
            fd = open(&cp[5], 64 | 1 | append, 256 | 128 | (256 >> 3));
            if (fd != -1)
              f = fdopen(fd, append ? "a" : "w");
            if (fd == -1 || f == ((void *)0)) {
              fprintf(stderr, "Couldn't open log file %s: %s\x0a", &cp[5], error_message((*__errno_location())));
              continue;
            }
            ((void)fcntl((fileno(f)), 2, 1));
            log_control.log_entries[i].log_union.log_file.lf_filep = f;
            log_control.log_entries[i].log_type = K_LOG_FILE;
            log_control.log_entries[i].log_union.log_file.lf_fname = &cp[5];
          }
        } else
          if (!strncasecmp(cp, "SYSLOG", 6)) {
            error = 0;
            log_control.log_entries[i].log_union.log_syslog.ls_facility = (4 << 3);
            if (cp[6] == ':') {
              cp2 = strchr(&cp[7], ':');
              if (cp2) {
                savec = *cp2;
                *cp2 = '\x00';
                cp2++;
              }
              if (cp2) {
                static const struct c2lean_anon_1 facilities[19] = {
                  { "AUTH", (4 << 3) }, { "AUTHPRIV", (10 << 3) }, { "KERN", (0 << 3) }, { "USER", (1 << 3) }, { "MAIL", (2 << 3) }, { "DAEMON", (3 << 3) }, { "FTP", (11 << 3) }, { "LPR", (6 << 3) },
                  { "NEWS", (7 << 3) }, { "UUCP", (8 << 3) }, { "CRON", (9 << 3) }, { "LOCAL0", (16 << 3) }, { "LOCAL1", (17 << 3) }, { "LOCAL2", (18 << 3) }, { "LOCAL3", (19 << 3) }, { "LOCAL4", (20 << 3) },
                  { "LOCAL5", (21 << 3) }, { "LOCAL6", (22 << 3) }, { "LOCAL7", (23 << 3) }
                };
                unsigned int j;
                for (j = 0; j < (sizeof((facilities))) / (sizeof((facilities[0]))); j++)
                  if (!strcasecmp(cp2, facilities[j].name)) {
                    log_control.log_entries[i].log_union.log_syslog.ls_facility = facilities[j].value;
                    break;
                  }
                cp2.-;
                *cp2 = savec;
              }
            }
            if (!error) {
              log_control.log_entries[i].log_type = K_LOG_SYSLOG;
              do_openlog = 1;
              log_facility = log_control.log_entries[i].log_union.log_syslog.ls_facility;
            }
          } else
            if (!strcasecmp(cp, "STDERR")) {
              log_control.log_entries[i].log_union.log_file.lf_filep = fdopen(fileno(stderr), "w");
              if (log_control.log_entries[i].log_union.log_file.lf_filep) {
                log_control.log_entries[i].log_type = K_LOG_STDERR;
                log_control.log_entries[i].log_union.log_file.lf_fname = "standard error";
              }
            } else
              if (!strcasecmp(cp, "CONSOLE")) {
                log_control.log_entries[i].log_union.log_device.ld_filep = fopen("/dev/console", "a+");
                if (log_control.log_entries[i].log_union.log_device.ld_filep) {
                  ((void)fcntl((fileno(log_control.log_entries[i].log_union.log_device.ld_filep)), 2, 1));
                  log_control.log_entries[i].log_type = K_LOG_CONSOLE;
                  log_control.log_entries[i].log_union.log_device.ld_devname = "console";
                }
              } else
                if (!strncasecmp(cp, "DEVICE", 6)) {
                  if (cp[6] == '=') {
                    log_control.log_entries[i].log_union.log_device.ld_filep = fopen(&cp[7], "w");
                    if (log_control.log_entries[i].log_union.log_device.ld_filep) {
                      ((void)fcntl((fileno(log_control.log_entries[i].log_union.log_device.ld_filep)), 2, 1));
                      log_control.log_entries[i].log_type = K_LOG_DEVICE;
                      log_control.log_entries[i].log_union.log_device.ld_devname = &cp[7];
                    }
                  }
                }
        if (log_control.log_entries[i].log_type == K_LOG_NONE) {
          fprintf(stderr, dcgettext("mit-krb5", "%s: cannot parse <%s>\x0a", 5), whoami, cp);
          fprintf(stderr, dcgettext("mit-krb5", "%s: warning - logging entry syntax error\x0a", 5), whoami);
        } else
          ngood++;
      }
    }
    if (ngood == 0) {
      for (i = 0; i < log_control.log_nentries; i++)
        free(logging_specs[i]);
    }
    free(logging_specs);
  }
  if (ngood == 0) {
    if (log_control.log_entries)
      free(log_control.log_entries);
    log_control.log_entries = &def_log_entry;
    log_control.log_entries->log_type = K_LOG_SYSLOG;
    log_control.log_entries->log_2free = (krb5_pointer)((void *)0);
    log_facility = log_control.log_entries->log_union.log_syslog.ls_facility = (4 << 3);
    do_openlog = 1;
    log_control.log_nentries = 1;
  }
  if (log_control.log_nentries) {
    log_control.log_whoami = strdup(whoami);
    log_control.log_hostname = (char *)malloc(64 + 1);
    if (log_control.log_hostname) {
      if (gethostname(log_control.log_hostname, 64) == -1) {
        free(log_control.log_hostname);
        log_control.log_hostname = ((void *)0);
      } else
        log_control.log_hostname[64] = '\x00';
    }
    if (do_openlog) {
      openlog(whoami, 8 | 1, log_facility);
      log_control.log_opened = 1;
    }
    if (do_com_err)
      (void)set_com_err_hook(klog_com_err_proc);
  }
  return ((log_control.log_nentries) ? 0 : 2);
}

c_fn void krb5_klog_set_context(krb5_context kcontext) {
  err_context = kcontext;
}

c_fn void krb5_klog_close(krb5_context kcontext) {
  int lindex;
  (void)reset_com_err_hook();
  for (lindex = 0; lindex < log_control.log_nentries; lindex++) {
    switch (log_control.log_entries[lindex].log_type) {
    case K_LOG_FILE:
    case K_LOG_STDERR:
      fclose(log_control.log_entries[lindex].log_union.log_file.lf_filep);
    break;
    case K_LOG_CONSOLE:
    case K_LOG_DEVICE:
      fclose(log_control.log_entries[lindex].log_union.log_device.ld_filep);
    break;
    case K_LOG_SYSLOG:
      break;
    default:
      break;
    }
    if (log_control.log_entries[lindex].log_2free)
      free(log_control.log_entries[lindex].log_2free);
  }
  if (log_control.log_entries != &def_log_entry)
    free(log_control.log_entries);
  log_control.log_entries = (struct log_entry *)((void *)0);
  log_control.log_nentries = 0;
  if (log_control.log_whoami)
    free(log_control.log_whoami);
  log_control.log_whoami = (char *)((void *)0);
  if (log_control.log_hostname)
    free(log_control.log_hostname);
  log_control.log_hostname = (char *)((void *)0);
  if (log_control.log_opened)
    closelog();
}

c_fn static const char * severity2string(int severity) {
  int s;
  const char * ss;
  s = severity & 7;
  ss = "???";
  switch (s) {
  case 0:
    ss = dcgettext("mit-krb5", "EMERGENCY", 5);
  break;
  case 1:
    ss = dcgettext("mit-krb5", "ALERT", 5);
  break;
  case 2:
    ss = dcgettext("mit-krb5", "CRITICAL", 5);
  break;
  case 3:
    ss = dcgettext("mit-krb5", "Error", 5);
  break;
  case 4:
    ss = dcgettext("mit-krb5", "Warning", 5);
  break;
  case 5:
    ss = dcgettext("mit-krb5", "Notice", 5);
  break;
  case 6:
    ss = dcgettext("mit-krb5", "info", 5);
  break;
  case 7:
    ss = dcgettext("mit-krb5", "debug", 5);
  break;
  }
  return (ss);
}

c_proto static int klog_vsyslog(int priority, const char * format, va_list arglist);

c_fn static int klog_vsyslog(int priority, const char * format, va_list arglist) {
  char outbuf[2048];
  int lindex;
  char * syslogp;
  char * cp;
  time_t now;
  size_t soff;
  struct tm * tm;
  cp = outbuf;
  (void)time(&now);
  tm = localtime(&now);
  if (tm == ((void *)0))
    return (-1);
  soff = strftime(outbuf, (sizeof((outbuf))), "%b %d %H:%M:%S", tm);
  if (soff > 0)
    cp += soff;
  else
    return (-1);
  snprintf(cp, (sizeof((outbuf))) - (cp - outbuf), " %s %s[%ld](%s): ", log_control.log_hostname ? log_control.log_hostname : "", log_control.log_whoami ? log_control.log_whoami : "", (long)getpid(), severity2string(priority));
  syslogp = &outbuf[strlen(outbuf)];
  vsnprintf(syslogp, (sizeof((outbuf))) - (syslogp - outbuf), format, arglist);
  if (log_control.log_nentries == 0) {
    syslog(priority, "%s", syslogp);
  }
  for (lindex = 0; lindex < log_control.log_nentries; lindex++) {
    if (priority == 7 && !log_control.log_debug && log_control.log_entries[lindex].log_type != K_LOG_SYSLOG)
      continue;
    switch (log_control.log_entries[lindex].log_type) {
    case K_LOG_FILE:
    case K_LOG_STDERR:
      if (fprintf(log_control.log_entries[lindex].log_union.log_file.lf_filep, "%s\x0a", outbuf) < 0) {
        fprintf(stderr, dcgettext("mit-krb5", "%s: error writing to %s\x0a", 5), log_control.log_whoami, log_control.log_entries[lindex].log_union.log_file.lf_fname);
      } else {
        fflush(log_control.log_entries[lindex].log_union.log_file.lf_filep);
      }
    break;
    case K_LOG_CONSOLE:
    case K_LOG_DEVICE:
      if (((fprintf(log_control.log_entries[lindex].log_union.log_device.ld_filep, "%s\x0d\x0a", outbuf) >= 0) ? (fflush(log_control.log_entries[lindex].log_union.log_device.ld_filep), 0) : -1) < 0) {
        fprintf(stderr, dcgettext("mit-krb5", "%s: error writing to %s device\x0a", 5), log_control.log_whoami, log_control.log_entries[lindex].log_union.log_device.ld_devname);
      }
    break;
    case K_LOG_SYSLOG:
      syslog(priority, "%s", syslogp);
    break;
    default:
      break;
    }
  }
  return (0);
}

c_fn int krb5_klog_syslog(int priority, const char * format, ...) {
  int retval;
  va_list pvar;
  __builtin_va_start(pvar, format);
  retval = klog_vsyslog(priority, format, pvar);
  __builtin_va_end(pvar);
  return (retval);
}

c_fn void krb5_klog_reopen(krb5_context kcontext) {
  int lindex;
  FILE * f;
  for (lindex = 0; lindex < log_control.log_nentries; lindex++) {
    if (log_control.log_entries[lindex].log_type == K_LOG_FILE) {
      fclose(log_control.log_entries[lindex].log_union.log_file.lf_filep);
      f = fopen(log_control.log_entries[lindex].log_union.log_file.lf_fname, "a+");
      if (f) {
        ((void)fcntl((fileno(f)), 2, 1));
        log_control.log_entries[lindex].log_union.log_file.lf_filep = f;
      } else {
        fprintf(stderr, dcgettext("mit-krb5", "Couldn't open log file %s: %s\x0a", 5), log_control.log_entries[lindex].log_union.log_file.lf_fname, error_message((*__errno_location())));
      }
    }
  }
}

c_tu_end sourceTU

end Krb5.LibKadm5.Logger
