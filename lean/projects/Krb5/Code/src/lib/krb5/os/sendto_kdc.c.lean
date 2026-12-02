import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibKrb5Os.SendtoKdc

open C99

c_tu_begin sourceTU "src/lib/krb5/os/sendto_kdc.c"


c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_typedef long __time_t;

c_typedef long __suseconds_t;

c_typedef long __ssize_t;

c_typedef unsigned int __socklen_t;

c_typedef __ssize_t ssize_t;

c_typedef __time_t time_t;

c_typedef unsigned long size_t;

c_typedef __int32_t int32_t;

c_typedef __int64_t int64_t;

c_fn static inline __uint16_t __bswap_16(__uint16_t __bsx) {
  return ((__uint16_t)((((__bsx) >> 8) & 255) | (((__bsx) & 255) << 8)));
}

c_fn static inline __uint32_t __bswap_32(__uint32_t __bsx) {
  return ((((__bsx) & 4278190080U) >> 24) | (((__bsx) & 16711680U) >> 8) | (((__bsx) & 65280U) << 8) | (((__bsx) & 255U) << 24));
}

c_fn static inline __uint64_t __bswap_64(__uint64_t __bsx) {
  return ((((__bsx) & 18374686479671623680ULL) >> 56) | (((__bsx) & 71776119061217280ULL) >> 40) | (((__bsx) & 280375465082880ULL) >> 24) | (((__bsx) & 1095216660480ULL) >> 8) | (((__bsx) & 4278190080ULL) << 8) | (((__bsx) & 16711680ULL) << 24) | (((__bsx) & 65280ULL) << 40) | (((__bsx) & 255ULL) << 56));
}

c_struct timeval {
  __time_t tv_sec;
  __suseconds_t tv_usec;
};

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

c_pp "extern char * strstr(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern char * strstr(const char * __haystack, const char * __needle);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_pp "extern char * strerror(int) __attribute__((nothrow));"
c_proto extern char * strerror(int __errnum);

c_pp "extern void explicit_bzero(void *, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void explicit_bzero(void * __s, size_t __n);

c_pp "extern size_t strlcpy(char *restrict, const char *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern size_t strlcpy(char * __dest, const char * __src, size_t __n);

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

c_pp "extern int snprintf(char *restrict, size_t, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int snprintf(char * __s, size_t __maxlen, const char * __format, ...);

c_struct iovec {
  void * iov_base;
  size_t iov_len;
};

c_proto extern int fcntl(int __fd, int __cmd, ...);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_typedef __socklen_t socklen_t;

c_proto extern int close(int __fd);

c_proto extern ssize_t read(int __fd, void * __buf, size_t __nbytes);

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

c_pp "extern char * dcgettext(const char *, const char *, int) __attribute__((nothrow));"
c_proto extern char * dcgettext(const char * __domainname, const char * __msgid, int __category);

c_fwd struct _profile_t;

c_typedef uint8_t krb5_octet;

c_typedef int32_t krb5_int32;

c_typedef uint32_t krb5_ui_4;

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

c_typedef krb5_principal_data * krb5_principal;

c_typedef const krb5_principal_data * krb5_const_principal;

c_fwd struct _krb5_context;

c_typedef struct _krb5_context * krb5_context;

c_struct _krb5_authdata {
  krb5_magic magic;
  krb5_authdatatype ad_type;
  unsigned int length;
  krb5_octet * contents;
};

c_typedef struct _krb5_authdata krb5_authdata;

c_struct _krb5_error {
  krb5_magic magic;
  krb5_timestamp ctime;
  krb5_int32 cusec;
  krb5_int32 susec;
  krb5_timestamp stime;
  krb5_ui_4 error;
  krb5_principal client;
  krb5_principal server;
  krb5_data text;
  krb5_data e_data;
};

c_typedef struct _krb5_error krb5_error;

c_proto void krb5_free_error(krb5_context context, krb5_error * val);

c_proto void krb5_free_data(krb5_context context, krb5_data * val);

c_proto void krb5_free_data_contents(krb5_context context, krb5_data * val);

c_typedef krb5_int32 krb5_prompt_type;

c_proto void krb5_set_error_message(krb5_context ctx, krb5_error_code code, const char * fmt, ...);

c_struct _krb5_trace_info {
  const char * message;
};

c_typedef struct _krb5_trace_info krb5_trace_info;

c_typedef void (*krb5_trace_callback)(krb5_context, const krb5_trace_info *, void *);

c_typedef krb5_error_code (*krb5_pre_send_fn)(krb5_context, void *, const krb5_data *, const krb5_data *, krb5_data * *, krb5_data * *);

c_typedef krb5_error_code (*krb5_post_recv_fn)(krb5_context, void *, krb5_error_code, const krb5_data *, const krb5_data *, const krb5_data *, krb5_data * *);

c_proto void krb5_set_kdc_send_hook(krb5_context context, krb5_pre_send_fn send_hook, void * data);

c_proto void krb5_set_kdc_recv_hook(krb5_context context, krb5_post_recv_fn recv_hook, void * data);

c_fwd struct krb5_plugin_vtable_st;

c_typedef struct krb5_plugin_vtable_st * krb5_plugin_vtable;

c_typedef krb5_error_code (*krb5_plugin_initvt_fn)(krb5_context, int, int, krb5_plugin_vtable);

c_typedef struct _profile_t * profile_t;

c_proto long profile_get_values(profile_t profile, const char *const * names, char * * * ret_values);

c_proto void profile_free_list(char * * list);

c_proto long profile_get_integer(profile_t profile, const char * name, const char * subname, const char * subsubname, int def_val, int * ret_default);

c_enum __socket_type {
  SOCK_STREAM = 1,
  SOCK_DGRAM = 2,
  SOCK_RAW = 3,
  SOCK_RDM = 4,
  SOCK_SEQPACKET = 5,
  SOCK_DCCP = 6,
  SOCK_PACKET = 10,
  SOCK_CLOEXEC = 524288,
  SOCK_NONBLOCK = 2048
};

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

c_struct linger {
  int l_onoff;
  int l_linger;
};

c_typedef union {
  struct sockaddr * restrict __sockaddr__;
  struct sockaddr_at * restrict __sockaddr_at__;
  struct sockaddr_ax25 * restrict __sockaddr_ax25__;
  struct sockaddr_dl * restrict __sockaddr_dl__;
  struct sockaddr_eon * restrict __sockaddr_eon__;
  struct sockaddr_in * restrict __sockaddr_in__;
  struct sockaddr_in6 * restrict __sockaddr_in6__;
  struct sockaddr_inarp * restrict __sockaddr_inarp__;
  struct sockaddr_ipx * restrict __sockaddr_ipx__;
  struct sockaddr_iso * restrict __sockaddr_iso__;
  struct sockaddr_ns * restrict __sockaddr_ns__;
  struct sockaddr_un * restrict __sockaddr_un__;
  struct sockaddr_x25 * restrict __sockaddr_x25__;
} __SOCKADDR_ARG;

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

c_pp "extern int socket(int, int, int) __attribute__((nothrow));"
c_proto extern int socket(int __domain, int __type, int __protocol);

c_proto extern int connect(int __fd, __CONST_SOCKADDR_ARG __addr, socklen_t __len);

c_pp "extern int getpeername(int, __SOCKADDR_ARG, socklen_t *restrict) __attribute__((nothrow));"
c_proto extern int getpeername(int __fd, __SOCKADDR_ARG __addr, socklen_t * __len);

c_proto extern ssize_t send(int __fd, const void * __buf, size_t __n, int __flags);

c_proto extern ssize_t recv(int __fd, void * __buf, size_t __n, int __flags);

c_proto extern ssize_t sendmsg(int __fd, const struct msghdr * __message, int __flags);

c_pp "extern int getsockopt(int, int, int, void *restrict, socklen_t *restrict) __attribute__((nothrow));"
c_proto extern int getsockopt(int __fd, int __level, int __optname, void * __optval, socklen_t * __optlen);

c_pp "extern int setsockopt(int, int, int, const void *, socklen_t) __attribute__((nothrow));"
c_proto extern int setsockopt(int __fd, int __level, int __optname, const void * __optval, socklen_t __optlen);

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

c_struct addrinfo {
  int ai_flags;
  int ai_family;
  int ai_socktype;
  int ai_protocol;
  socklen_t ai_addrlen;
  struct sockaddr * ai_addr;
  char * ai_canonname;
  struct addrinfo * ai_next;
};

c_pp "extern int gettimeofday(struct timeval *restrict, void *restrict) __attribute__((nothrow, nonnull(1)));"
c_proto extern int gettimeofday(struct timeval * __tv, void * __tz);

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

c_proto void k5_buf_add_fmt(struct k5buf * buf, const char * fmt, ...);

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

c_proto void krb5int_trace(krb5_context context, const char * fmt, ...);

c_struct _krb5_kkdcp_message {
  krb5_data kerb_message;
  krb5_data target_domain;
  krb5_int32 dclocator_hint;
};

c_typedef struct _krb5_kkdcp_message krb5_kkdcp_message;

c_proto krb5_error_code krb5_sendto_kdc(krb5_context arg0, const krb5_data * arg1, const krb5_data * arg2, krb5_data * arg3, int * arg4, int arg5);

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

c_proto void k5_free_kkdcp_message(krb5_context context, krb5_kkdcp_message * val);

c_fwd struct plugin_file_handle;

c_struct plugin_dir_handle {
  struct plugin_file_handle * * files;
};

c_fwd struct plugin_mapping;

c_struct plugin_interface {
  struct plugin_mapping * * modules;
  krb5_boolean configured;
};

c_proto krb5_error_code k5_plugin_load(krb5_context context, int interface_id, const char * modname, krb5_plugin_initvt_fn * module);

c_proto krb5_error_code k5_plugin_register_dyn(krb5_context context, int interface_id, const char * modname, const char * modsubdir);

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

c_proto krb5_error_code encode_krb5_kkdcp_message(const krb5_kkdcp_message * arg0, krb5_data * * arg1);

c_proto krb5_error_code decode_krb5_error(const krb5_data * output, krb5_error * * rep);

c_proto krb5_error_code decode_krb5_kkdcp_message(const krb5_data * arg0, krb5_kkdcp_message * * arg1);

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

c_fwd struct k5_tls_handle_st;

c_typedef struct k5_tls_handle_st * k5_tls_handle;

c_typedef enum { DATA_READ, DONE, WANT_READ, WANT_WRITE, ERROR_TLS } k5_tls_status;

c_typedef krb5_error_code (*k5_tls_setup_fn)(krb5_context, int, const char *, char * *, k5_tls_handle *);

c_typedef k5_tls_status (*k5_tls_write_fn)(krb5_context, k5_tls_handle, const void *, size_t);

c_typedef k5_tls_status (*k5_tls_read_fn)(krb5_context, k5_tls_handle, void *, size_t, size_t *);

c_typedef void (*k5_tls_free_handle_fn)(krb5_context, k5_tls_handle);

c_struct k5_tls_vtable_st {
  k5_tls_setup_fn setup;
  k5_tls_write_fn write;
  k5_tls_read_fn read;
  k5_tls_free_handle_fn free_handle;
};

c_proto extern int krb5int_getaddrinfo(const char * node, const char * service, const struct addrinfo * hints, struct addrinfo * * aip);

c_proto extern void krb5int_freeaddrinfo(struct addrinfo * ai);

c_typedef enum { TCP_OR_UDP = 0, TCP, UDP, HTTPS, UNIXSOCK } k5_transport;

c_typedef enum { UDP_FIRST = 0, UDP_LAST, NO_UDP, ONLY_UDP } k5_transport_strategy;

c_struct server_entry {
  char * hostname;
  int port;
  k5_transport transport;
  char * uri_path;
  int family;
  int primary;
  size_t addrlen;
  struct sockaddr_storage addr;
};

c_struct serverlist {
  struct server_entry * servers;
  size_t nservers;
};

c_fwd struct kdclist;

c_struct remote_address {
  k5_transport transport;
  int family;
  socklen_t len;
  struct sockaddr_storage saddr;
};

c_struct sendto_callback_info {
  int (*pfn_callback)(int, void *, krb5_data *);
  void (*pfn_cleanup)(void *, krb5_data *);
  void * data;
};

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

c_proto krb5_error_code k5_locate_kdc(krb5_context context, const krb5_data * realm, struct serverlist * serverlist, krb5_boolean get_primaries, krb5_boolean no_udp);

c_proto void k5_free_serverlist(struct serverlist * arg0);

c_proto krb5_error_code k5_kdclist_add(struct kdclist * kdcs, const krb5_data * realm, struct server_entry * server);

c_proto krb5_error_code k5_sendto(krb5_context context, const krb5_data * message, const krb5_data * realm, const struct serverlist * addrs, k5_transport_strategy strategy, struct sendto_callback_info * callback_info, krb5_data * reply, struct sockaddr * remoteaddr, socklen_t * remoteaddrlen, int * server_used, int (*msg_handler)(krb5_context, const krb5_data *, void *), void * msg_handler_data);

c_proto krb5_error_code k5_sendto_kdc(krb5_context context, const krb5_data * message, const krb5_data * realm, krb5_boolean use_primary, krb5_boolean no_udp, krb5_data * reply_out, struct kdclist * hist);

c_typedef unsigned long nfds_t;

c_struct pollfd {
  int fd;
  short events;
  short revents;
};

c_proto extern int poll(struct pollfd * __fds, nfds_t __nfds, int __timeout);

c_pp "extern int ioctl(int, unsigned long, ...) __attribute__((nothrow));"
c_proto extern int ioctl(int __fd, unsigned long __request, ...);

c_typedef int64_t time_ms;

c_struct select_state {
  struct pollfd fds[1024];
  int nfds;
};

c_enum conn_states {
  INITIALIZING,
  CONNECTING,
  WRITING,
  READING,
  FAILED
};

c_struct incoming_message {
  size_t bufsizebytes_read;
  size_t bufsize;
  size_t pos;
  char * buf;
  unsigned char bufsizebytes[4];
  size_t n_left;
};

c_struct outgoing_message {
  sg_buf sgbuf[2];
  sg_buf * sgp;
  int sg_count;
  unsigned char msg_len_buf[4];
};

c_fwd struct conn_state;

c_typedef_fn krb5_boolean fd_handler_fn(krb5_context, const krb5_data *, struct conn_state *, struct select_state *);

c_struct conn_state {
  int fd;
  enum conn_states state;
  fd_handler_fn * service_connect;
  fd_handler_fn * service_write;
  fd_handler_fn * service_read;
  struct remote_address addr;
  struct incoming_message in;
  struct outgoing_message out;
  krb5_data callback_buffer;
  size_t server_index;
  struct conn_state * next;
  krb5_boolean defer;
  struct {
    const char * uri_path;
    const char * servername;
    char port[6];
    char * https_request;
    k5_tls_handle tls;
  } http;
};

c_fn static krb5_error_code init_tls_vtable(krb5_context context) {
  krb5_plugin_initvt_fn initfn;
  krb5_error_code ret;
  if (context->tls != ((void *)0))
    return 0;
  context->tls = calloc(1, (sizeof((*context->tls))));
  if (context->tls == ((void *)0))
    return 12;
  k5_plugin_register_dyn(context, 8, "k5tls", "tls");
  ret = k5_plugin_load(context, 8, "k5tls", &initfn);
  if (!ret)
    (*initfn)(context, 0, 0, (krb5_plugin_vtable)context->tls);
  else
    do {
      if (context->trace_callback != ((void *)0))
        krb5int_trace(context, "Error loading k5tls module: {kerr}", ret);
    } while (0);
  return 0;
}

c_fn static krb5_error_code get_curtime_ms(time_ms * time_out) {
  struct timeval tv;
  *time_out = 0;
  if (gettimeofday(&tv, 0))
    return (*__errno_location());
  *time_out = (time_ms)tv.tv_sec * 1000 + tv.tv_usec / 1000;
  return 0;
}

c_fn static void free_http_tls_data(krb5_context context, struct conn_state * state) {
  if (state->http.tls != ((void *)0))
    context->tls->free_handle(context, state->http.tls);
  state->http.tls = ((void *)0);
  free(state->http.https_request);
  state->http.https_request = ((void *)0);
}

c_fn static inline struct pollfd * find_pollfd(struct select_state * selstate, int fd) {
  int i;
  for (i = 0; i < selstate->nfds; i++) {
    if (selstate->fds[i].fd == fd)
      return &selstate->fds[i];
  }
  abort();
}

c_fn static void cm_init_selstate(struct select_state * selstate) {
  selstate->nfds = 0;
}

c_fn static krb5_boolean cm_add_fd(struct select_state * selstate, int fd) {
  if (selstate->nfds >= 1024)
    return 0;
  selstate->fds[selstate->nfds].fd = fd;
  selstate->fds[selstate->nfds].events = 0;
  selstate->nfds++;
  return 1;
}

c_fn static void cm_remove_fd(struct select_state * selstate, int fd) {
  struct pollfd * pfd = find_pollfd(selstate, fd);
  *pfd = selstate->fds[selstate->nfds - 1];
  selstate->nfds.-;
}

c_fn static void cm_read(struct select_state * selstate, int fd) {
  find_pollfd(selstate, fd)->events = 1;
}

c_fn static void cm_write(struct select_state * selstate, int fd) {
  find_pollfd(selstate, fd)->events = 4;
}

c_fn static unsigned int cm_get_ssflags(struct select_state * selstate, int fd) {
  struct pollfd * pfd = find_pollfd(selstate, fd);
  if (pfd->revents != 0 && !(pfd->revents & (1 | 4)))
    return 4;
  return ((pfd->revents & 1) ? 1 : 0) | ((pfd->revents & 4) ? 2 : 0) | ((pfd->revents & 8) ? 4 : 0);
}

c_fn static krb5_error_code cm_select_or_poll(const struct select_state * in, time_ms endtime, struct select_state * out, int * sret) {
  krb5_error_code retval;
  time_ms curtime;
  time_ms interval;
  if (endtime != 0) {
    retval = get_curtime_ms(&curtime);
    if (retval != 0)
      return retval;
    interval = (curtime < endtime) ? endtime - curtime : 0;
  } else {
    interval = -1;
  }
  *out = *in;
  *sret = poll(out->fds, out->nfds, interval);
  return (*sret < 0) ? (*__errno_location()) : 0;
}

c_fn static int socktype_for_transport(k5_transport transport) {
  switch (transport) {
  case UDP:
    return SOCK_DGRAM;
  case TCP:
  case HTTPS:
  case UNIXSOCK:
    return SOCK_STREAM;
  default:
    return 0;
  }
}

c_fn static int check_for_svc_unavailable(krb5_context context, const krb5_data * reply, void * msg_handler_data) {
  krb5_error_code * retval = (krb5_error_code *)msg_handler_data;
  *retval = 0;
  if (((reply != ((void *)0)) && (reply)->length && ((((reply)->data[0] & ~32) == ((30) | 64))))) {
    krb5_error * err_reply;
    if (decode_krb5_error(reply, &err_reply) == 0) {
      *retval = err_reply->error;
      krb5_free_error(context, err_reply);
      return (*retval != 29);
    }
  }
  return 1;
}

c_fn void krb5_set_kdc_send_hook(krb5_context context, krb5_pre_send_fn send_hook, void * data) {
  context->kdc_send_hook = send_hook;
  context->kdc_send_hook_data = data;
}

c_fn void krb5_set_kdc_recv_hook(krb5_context context, krb5_post_recv_fn recv_hook, void * data) {
  context->kdc_recv_hook = recv_hook;
  context->kdc_recv_hook_data = data;
}

c_fn krb5_error_code k5_sendto_kdc(krb5_context context, const krb5_data * message, const krb5_data * realm, krb5_boolean use_primary, krb5_boolean no_udp, krb5_data * reply_out, struct kdclist * kdcs) {
  krb5_error_code retval;
  krb5_error_code oldret;
  krb5_error_code err;
  struct serverlist servers;
  int server_used = -1;
  k5_transport_strategy strategy;
  krb5_data reply = empty_data();
  krb5_data * hook_message = ((void *)0);
  krb5_data * hook_reply = ((void *)0);
  *reply_out = empty_data();
  do {
    if (context->trace_callback != ((void *)0))
      krb5int_trace(context, "Sending request ({int} bytes) to {data}{str}{str}", message->length, realm, (use_primary) ? " (primary)" : "", (no_udp) ? " (tcp only)" : "");
  } while (0);
  if (!no_udp && context->udp_pref_limit < 0) {
    int tmp;
    retval = profile_get_integer(context->profile, "libdefaults", "udp_preference_limit", 0, 1465, &tmp);
    if (retval)
      return retval;
    if (tmp < 0)
      tmp = 1465;
    else
      if (tmp > 32700)
        tmp = 32700;
    context->udp_pref_limit = tmp;
  }
  if (no_udp)
    strategy = NO_UDP;
  else
    if (message->length <= (unsigned int)context->udp_pref_limit)
      strategy = UDP_FIRST;
    else
      strategy = UDP_LAST;
  retval = k5_locate_kdc(context, realm, &servers, use_primary, no_udp);
  if (retval)
    return retval;
  if (context->kdc_send_hook != ((void *)0)) {
    retval = context->kdc_send_hook(context, context->kdc_send_hook_data, realm, message, &hook_message, &hook_reply);
    if (retval)
      goto cleanup;
    if (hook_reply != ((void *)0)) {
      *reply_out = *hook_reply;
      free(hook_reply);
      goto cleanup;
    }
    if (hook_message != ((void *)0))
      message = hook_message;
  }
  err = 0;
  retval = k5_sendto(context, message, realm, &servers, strategy, ((void *)0), &reply, ((void *)0), ((void *)0), &server_used, check_for_svc_unavailable, &err);
  if (retval == (-1765328228L)) {
    if (err == 29) {
      retval = (-1765328355L);
    } else {
      krb5_set_error_message(context, retval, dcgettext("mit-krb5", "Cannot contact any KDC for realm '%.*s'", 5), realm->length, realm->data);
    }
  }
  if (context->kdc_recv_hook != ((void *)0)) {
    oldret = retval;
    retval = context->kdc_recv_hook(context, context->kdc_recv_hook_data, retval, realm, message, &reply, &hook_reply);
    if (oldret && !retval) {
      ((void)(sizeof((__assert_single_arg(hook_reply != ((void *)0))))), __c_stmt_expr({ if (hook_reply != ((void *)0)) { } else __assert_fail("hook_reply != NULL", "sendto_kdc.c", 541, __PRETTY_FUNCTION__); }));
    }
  }
  if (retval)
    goto cleanup;
  if (hook_reply != ((void *)0)) {
    *reply_out = *hook_reply;
    free(hook_reply);
    goto cleanup;
  }
  *reply_out = reply;
  reply = empty_data();
  if (kdcs != ((void *)0) && server_used != -1)
    retval = k5_kdclist_add(kdcs, realm, &servers.servers[server_used]);
  cleanup:
  krb5_free_data(context, hook_message);
  krb5_free_data_contents(context, &reply);
  k5_free_serverlist(&servers);
  return retval;
}

c_fn krb5_error_code krb5_sendto_kdc(krb5_context context, const krb5_data * message, const krb5_data * realm, krb5_data * reply_out, int * use_primary, int no_udp) {
  return k5_sendto_kdc(context, message, realm, *use_primary, no_udp, reply_out, ((void *)0));
}

c_proto static krb5_boolean service_tcp_connect(krb5_context arg0, const krb5_data * arg1, struct conn_state * arg2, struct select_state * arg3);

c_proto static krb5_boolean service_tcp_write(krb5_context arg0, const krb5_data * arg1, struct conn_state * arg2, struct select_state * arg3);

c_proto static krb5_boolean service_tcp_read(krb5_context arg0, const krb5_data * arg1, struct conn_state * arg2, struct select_state * arg3);

c_proto static krb5_boolean service_udp_read(krb5_context arg0, const krb5_data * arg1, struct conn_state * arg2, struct select_state * arg3);

c_proto static krb5_boolean service_https_write(krb5_context arg0, const krb5_data * arg1, struct conn_state * arg2, struct select_state * arg3);

c_proto static krb5_boolean service_https_read(krb5_context arg0, const krb5_data * arg1, struct conn_state * arg2, struct select_state * arg3);

c_fn static krb5_error_code make_proxy_request(struct conn_state * state, const krb5_data * realm, const krb5_data * message, char * * req_out, size_t * len_out) {
  krb5_kkdcp_message pm;
  krb5_data * encoded_pm = ((void *)0);
  struct k5buf buf;
  const char * uri_path;
  krb5_error_code ret;
  *req_out = ((void *)0);
  *len_out = 0;
  memset(&pm, 0, (sizeof((pm))));
  ret = alloc_data(&pm.kerb_message, message->length + 4);
  if (ret != 0)
    goto cleanup;
  store_32_be(message->length, pm.kerb_message.data);
  memcpy(pm.kerb_message.data + 4, message->data, message->length);
  pm.target_domain = *realm;
  ret = encode_krb5_kkdcp_message(&pm, &encoded_pm);
  if (ret != 0)
    goto cleanup;
  k5_buf_init_dynamic(&buf);
  uri_path = (state->http.uri_path != ((void *)0)) ? state->http.uri_path : "";
  k5_buf_add_fmt(&buf, "POST /%s HTTP/1.0\x0d\x0a", uri_path);
  k5_buf_add_fmt(&buf, "Host: %s:%s\x0d\x0a", state->http.servername, state->http.port);
  k5_buf_add(&buf, "Cache-Control: no-cache\x0d\x0a");
  k5_buf_add(&buf, "Pragma: no-cache\x0d\x0a");
  k5_buf_add(&buf, "User-Agent: kerberos/1.0\x0d\x0a");
  k5_buf_add(&buf, "Content-type: application/kerberos\x0d\x0a");
  k5_buf_add_fmt(&buf, "Content-Length: %d\x0d\x0a\x0d\x0a", encoded_pm->length);
  k5_buf_add_len(&buf, encoded_pm->data, encoded_pm->length);
  if (k5_buf_status(&buf) != 0) {
    ret = 12;
    goto cleanup;
  }
  *req_out = buf.data;
  *len_out = buf.len;
  cleanup:
  krb5_free_data_contents(((void *)0), &pm.kerb_message);
  krb5_free_data(((void *)0), encoded_pm);
  return ret;
}

c_fn static krb5_error_code set_transport_message(struct conn_state * state, const krb5_data * realm, const krb5_data * message) {
  struct outgoing_message * out = &state->out;
  char * req = ((void *)0);
  size_t reqlen;
  krb5_error_code ret;
  if (message == ((void *)0) || message->length == 0)
    return 0;
  if (state->addr.transport == TCP || state->addr.transport == UNIXSOCK) {
    store_32_be(message->length, out->msg_len_buf);
    ((&out->sgbuf[0])->iov_base = (char *)(out->msg_len_buf), (&out->sgbuf[0])->iov_len = (4));
    ((&out->sgbuf[1])->iov_base = (char *)(message->data), (&out->sgbuf[1])->iov_len = (message->length));
    out->sg_count = 2;
    return 0;
  } else
    if (state->addr.transport == HTTPS) {
      ret = make_proxy_request(state, realm, message, &req, &reqlen);
      if (ret != 0)
        return ret;
      ((&state->out.sgbuf[0])->iov_base = (char *)(req), (&state->out.sgbuf[0])->iov_len = (reqlen));
      ((&state->out.sgbuf[1])->iov_base = (char *)(0), (&state->out.sgbuf[1])->iov_len = (0));
      state->out.sg_count = 1;
      free(state->http.https_request);
      state->http.https_request = req;
      return 0;
    } else {
      ((&out->sgbuf[0])->iov_base = (char *)(message->data), (&out->sgbuf[0])->iov_len = (message->length));
      ((&out->sgbuf[1])->iov_base = (char *)(((void *)0)), (&out->sgbuf[1])->iov_len = (0));
      out->sg_count = 1;
      return 0;
    }
}

c_fn static krb5_error_code add_connection(struct conn_state * * conns, k5_transport transport, krb5_boolean defer, struct addrinfo * ai, size_t server_index, const krb5_data * realm, const char * hostname, const char * port, const char * uri_path, char * * udpbufp) {
  struct conn_state * state;
  struct conn_state * * tailptr;
  state = calloc(1, (sizeof((*state))));
  if (state == ((void *)0))
    return 12;
  state->state = INITIALIZING;
  state->out.sgp = state->out.sgbuf;
  state->addr.transport = transport;
  state->addr.family = ai->ai_family;
  state->addr.len = ai->ai_addrlen;
  memcpy(&state->addr.saddr, ai->ai_addr, ai->ai_addrlen);
  state->defer = defer;
  state->fd = ((int)~0);
  state->server_index = server_index;
  ((&state->out.sgbuf[1])->iov_base = (char *)(((void *)0)), (&state->out.sgbuf[1])->iov_len = (0));
  if (transport == TCP || transport == UNIXSOCK) {
    state->service_connect = service_tcp_connect;
    state->service_write = service_tcp_write;
    state->service_read = service_tcp_read;
  } else
    if (transport == HTTPS) {
      ((void)(sizeof((__assert_single_arg(hostname != ((void *)0) && port != ((void *)0))))), __c_stmt_expr({ if (hostname != ((void *)0) && port != ((void *)0)) { } else __assert_fail("hostname != NULL && port != NULL", "sendto_kdc.c", 722, __PRETTY_FUNCTION__); }));
      state->service_connect = service_tcp_connect;
      state->service_write = service_https_write;
      state->service_read = service_https_read;
      state->http.uri_path = uri_path;
      state->http.servername = hostname;
      strlcpy(state->http.port, port, 6);
    } else {
      state->service_connect = ((void *)0);
      state->service_write = ((void *)0);
      state->service_read = service_udp_read;
      if (*udpbufp == ((void *)0)) {
        *udpbufp = malloc(65536);
        if (*udpbufp == ((void *)0)) {
          free(state);
          return 12;
        }
      }
      state->in.buf = *udpbufp;
      state->in.bufsize = 65536;
    }
  for (tailptr = conns; *tailptr != ((void *)0); tailptr = &(*tailptr)->next)
    ;
  *tailptr = state;
  return 0;
}

c_fn static int translate_ai_error(int err) {
  switch (err) {
  case 0:
    return 0;
  case -1:
  case -6:
  case -7:
  case -8:
    return 22;
  case -3:
    return 11;
  case -10:
    return 12;
  case -9:
  case -5:
  case -2:
    return 0;
  case -12:
    return 22;
  case -11:
    return (*__errno_location());
  default:
    return 22;
  }
}

c_fn static krb5_error_code resolve_server(krb5_context context, const krb5_data * realm, const struct serverlist * servers, size_t ind, k5_transport_strategy strategy, const krb5_data * message, char * * udpbufp, struct conn_state * * conns) {
  krb5_error_code retval;
  struct server_entry * entry = &servers->servers[ind];
  k5_transport transport;
  struct addrinfo * addrs;
  struct addrinfo * a;
  struct addrinfo hint;
  struct addrinfo ai;
  krb5_boolean defer = 0;
  int err;
  int result;
  char portbuf[6];
  if (strategy == NO_UDP && entry->transport == UDP)
    return 0;
  if (strategy == ONLY_UDP && entry->transport != UDP && entry->transport != TCP_OR_UDP)
    return 0;
  transport = (strategy == UDP_FIRST || strategy == ONLY_UDP) ? UDP : TCP;
  if (entry->transport != TCP_OR_UDP) {
    transport = entry->transport;
    defer = (entry->transport == TCP && strategy == UDP_FIRST) || (entry->transport == UDP && strategy == UDP_LAST);
  }
  if (entry->hostname == ((void *)0)) {
    ai.ai_socktype = socktype_for_transport(entry->transport);
    ai.ai_family = entry->family;
    ai.ai_addrlen = entry->addrlen;
    ai.ai_addr = ss2sa(&entry->addr);
    return add_connection(conns, entry->transport, defer, &ai, ind, realm, ((void *)0), ((void *)0), entry->uri_path, udpbufp);
  }
  memset(&hint, 0, (sizeof((hint))));
  hint.ai_family = entry->family;
  hint.ai_socktype = socktype_for_transport(transport);
  hint.ai_flags = 32;
  hint.ai_flags |= 1024;
  result = snprintf(portbuf, (sizeof((portbuf))), "%d", entry->port);
  if (((unsigned int)(result) >= (size_t)((sizeof((portbuf))))))
    return 22;
  do {
    if (context->trace_callback != ((void *)0))
      krb5int_trace(context, "Resolving hostname {str}", entry->hostname);
  } while (0);
  err = krb5int_getaddrinfo(entry->hostname, portbuf, &hint, &addrs);
  if (err)
    return translate_ai_error(err);
  retval = 0;
  for (a = addrs; a != 0 && retval == 0; a = a->ai_next) {
    retval = add_connection(conns, transport, defer, a, ind, realm, entry->hostname, portbuf, entry->uri_path, udpbufp);
  }
  if (retval == 0 && entry->transport == TCP_OR_UDP && (strategy == UDP_FIRST || strategy == UDP_LAST)) {
    transport = (strategy == UDP_FIRST) ? TCP : UDP;
    for (a = addrs; a != 0 && retval == 0; a = a->ai_next) {
      a->ai_socktype = socktype_for_transport(transport);
      retval = add_connection(conns, transport, 1, a, ind, realm, entry->hostname, portbuf, entry->uri_path, udpbufp);
    }
  }
  krb5int_freeaddrinfo(addrs);
  return retval;
}

c_fn static int start_connection(krb5_context context, struct conn_state * state, const krb5_data * message, struct select_state * selstate, const krb5_data * realm, struct sendto_callback_info * callback_info) {
  int fd;
  int e;
  int type;
  static const int one = 1;
  static const struct linger lopt = { 0, 0 };
  type = socktype_for_transport(state->addr.transport);
  fd = socket(state->addr.family, type, 0);
  if (fd == ((int)~0))
    return -1;
  ((void)fcntl((fd), 2, 1));
  ioctl(fd, 21537, (const void *)&one);
  if (state->addr.transport == TCP) {
    setsockopt(fd, 1, 13, &lopt, (sizeof((lopt))));
    do {
      if (context->trace_callback != ((void *)0))
        krb5int_trace(context, "Initiating TCP connection to {raddr}", &state->addr);
    } while (0);
  }
  e = socket_connect(fd, (struct sockaddr *)&state->addr.saddr, state->addr.len);
  if (e != 0) {
    if ((*__errno_location()) == 115 || (*__errno_location()) == 11) {
      state->state = CONNECTING;
      state->fd = fd;
    } else {
      (void)close(fd);
      state->state = FAILED;
      return -2;
    }
  } else {
    state->state = WRITING;
    state->fd = fd;
  }
  if (callback_info) {
    e = callback_info->pfn_callback(state->fd, callback_info->data, &state->callback_buffer);
    if (e != 0) {
      (void)close(fd);
      state->fd = ((int)~0);
      state->state = FAILED;
      return -3;
    }
    message = &state->callback_buffer;
  }
  e = set_transport_message(state, realm, message);
  if (e != 0) {
    do {
      if (context->trace_callback != ((void *)0))
        krb5int_trace(context, "Error preparing message to send to {raddr}: {errno}", &state->addr, e);
    } while (0);
    (void)close(state->fd);
    state->fd = ((int)~0);
    state->state = FAILED;
    return -4;
  }
  if (state->addr.transport == UDP) {
    ssize_t ret;
    sg_buf * sg = &state->out.sgbuf[0];
    do {
      if (context->trace_callback != ((void *)0))
        krb5int_trace(context, "Sending initial UDP request to {raddr}", &state->addr);
    } while (0);
    ret = send(state->fd, ((char *)(sg)->iov_base + 0), ((sg)->iov_len + 0), 0);
    if (ret < 0 || (size_t)ret != ((sg)->iov_len + 0)) {
      do {
        if (context->trace_callback != ((void *)0))
          krb5int_trace(context, "UDP error sending to {raddr}: {errno}", &state->addr, (*__errno_location()));
      } while (0);
      (void)close(state->fd);
      state->fd = ((int)~0);
      state->state = FAILED;
      return -5;
    } else {
      state->state = READING;
    }
  }
  if (!cm_add_fd(selstate, state->fd)) {
    (void)close(state->fd);
    state->fd = ((int)~0);
    state->state = FAILED;
    return -1;
  }
  if (state->state == CONNECTING || state->state == WRITING)
    cm_write(selstate, state->fd);
  else
    cm_read(selstate, state->fd);
  return 0;
}

c_fn static int maybe_send(krb5_context context, struct conn_state * conn, const krb5_data * message, struct select_state * selstate, const krb5_data * realm, struct sendto_callback_info * callback_info) {
  sg_buf * sg;
  ssize_t ret;
  if (conn->state == INITIALIZING) {
    return start_connection(context, conn, message, selstate, realm, callback_info);
  }
  if (conn->state == FAILED) {
    return -1;
  }
  if (conn->addr.transport != UDP) {
    return -1;
  }
  sg = &conn->out.sgbuf[0];
  do {
    if (context->trace_callback != ((void *)0))
      krb5int_trace(context, "Sending retry UDP request to {raddr}", &conn->addr);
  } while (0);
  ret = send(conn->fd, ((char *)(sg)->iov_base + 0), ((sg)->iov_len + 0), 0);
  if (ret < 0 || (size_t)ret != ((sg)->iov_len + 0)) {
    do {
      if (context->trace_callback != ((void *)0))
        krb5int_trace(context, "UDP error sending to {raddr}: {errno}", &conn->addr, (*__errno_location()));
    } while (0);
    return -1;
  }
  return 0;
}

c_fn static void kill_conn(krb5_context context, struct conn_state * conn, struct select_state * selstate) {
  free_http_tls_data(context, conn);
  if (socktype_for_transport(conn->addr.transport) == SOCK_STREAM)
    do {
      if (context->trace_callback != ((void *)0))
        krb5int_trace(context, "Terminating TCP connection to {raddr}", &conn->addr);
    } while (0);
  cm_remove_fd(selstate, conn->fd);
  close(conn->fd);
  conn->fd = ((int)~0);
  conn->state = FAILED;
}

c_fn static int get_so_error(int fd) {
  int e;
  int sockerr;
  socklen_t sockerrlen;
  sockerr = 0;
  sockerrlen = (sizeof((sockerr)));
  e = getsockopt(fd, 1, 4, &sockerr, &sockerrlen);
  if (e != 0) {
    e = (*__errno_location());
    return e;
  }
  return sockerr;
}

c_fn static krb5_boolean service_dispatch(krb5_context context, const krb5_data * realm, struct conn_state * conn, struct select_state * selstate, int ssflags) {
  if (ssflags & 4) {
    kill_conn(context, conn, selstate);
    return 0;
  }
  switch (conn->state) {
  case CONNECTING:
    ((void)(sizeof((__assert_single_arg(conn->service_connect != ((void *)0))))), __c_stmt_expr({ if (conn->service_connect != ((void *)0)) { } else __assert_fail("conn->service_connect != NULL", "sendto_kdc.c", 1085, __PRETTY_FUNCTION__); }));
  return conn->service_connect(context, realm, conn, selstate);
  case WRITING:
    ((void)(sizeof((__assert_single_arg(conn->service_write != ((void *)0))))), __c_stmt_expr({ if (conn->service_write != ((void *)0)) { } else __assert_fail("conn->service_write != NULL", "sendto_kdc.c", 1088, __PRETTY_FUNCTION__); }));
  return conn->service_write(context, realm, conn, selstate);
  case READING:
    ((void)(sizeof((__assert_single_arg(conn->service_read != ((void *)0))))), __c_stmt_expr({ if (conn->service_read != ((void *)0)) { } else __assert_fail("conn->service_read != NULL", "sendto_kdc.c", 1091, __PRETTY_FUNCTION__); }));
  return conn->service_read(context, realm, conn, selstate);
  default:
    abort();
  }
}

c_fn static krb5_boolean service_tcp_connect(krb5_context context, const krb5_data * realm, struct conn_state * conn, struct select_state * selstate) {
  int e = get_so_error(conn->fd);
  if (e) {
    do {
      if (context->trace_callback != ((void *)0))
        krb5int_trace(context, "TCP error connecting to {raddr}: {errno}", &conn->addr, e);
    } while (0);
    kill_conn(context, conn, selstate);
    return 0;
  }
  conn->state = WRITING;
  return conn->service_write(context, realm, conn, selstate);
}

c_fn static krb5_boolean service_tcp_write(krb5_context context, const krb5_data * realm, struct conn_state * conn, struct select_state * selstate) {
  ssize_t nwritten;
  int tmp;
  do {
    if (context->trace_callback != ((void *)0))
      krb5int_trace(context, "Sending TCP request to {raddr}", &conn->addr);
  } while (0);
  nwritten = ((tmp) = socket_sendmsg((conn->fd), (conn->out.sgp), (conn->out.sg_count)), (tmp));
  if (nwritten < 0) {
    do {
      if (context->trace_callback != ((void *)0))
        krb5int_trace(context, "TCP error sending to {raddr}: {errno}", &conn->addr, (*__errno_location()));
    } while (0);
    kill_conn(context, conn, selstate);
    return 0;
  }
  while (nwritten) {
    sg_buf * sgp = conn->out.sgp;
    if ((size_t)nwritten < ((sgp)->iov_len + 0)) {
      ((sgp)->iov_len < ((size_t)nwritten) ? (abort(), 0) : ((sgp)->iov_base = (char *)(sgp)->iov_base + ((size_t)nwritten), (sgp)->iov_len -= ((size_t)nwritten), 0));
      nwritten = 0;
    } else {
      nwritten -= ((sgp)->iov_len + 0);
      conn->out.sgp++;
      conn->out.sg_count.-;
    }
  }
  if (conn->out.sg_count == 0) {
    cm_read(selstate, conn->fd);
    conn->state = READING;
  }
  return 0;
}

c_fn static krb5_boolean service_tcp_read(krb5_context context, const krb5_data * realm, struct conn_state * conn, struct select_state * selstate) {
  ssize_t nread;
  int e = 0;
  struct incoming_message * in = &conn->in;
  if (in->bufsizebytes_read == 4) {
    nread = read(conn->fd, &in->buf[in->pos], in->n_left);
    if (nread <= 0) {
      e = nread ? (*__errno_location()) : 104;
      do {
        if (context->trace_callback != ((void *)0))
          krb5int_trace(context, "TCP error receiving from {raddr}: {errno}", &conn->addr, e);
      } while (0);
      kill_conn(context, conn, selstate);
      return 0;
    }
    in->n_left -= nread;
    in->pos += nread;
    if (in->n_left <= 0)
      return 1;
  } else {
    nread = read(conn->fd, in->bufsizebytes + in->bufsizebytes_read, 4 - in->bufsizebytes_read);
    if (nread <= 0) {
      e = nread ? (*__errno_location()) : 104;
      do {
        if (context->trace_callback != ((void *)0))
          krb5int_trace(context, "TCP error receiving from {raddr}: {errno}", &conn->addr, e);
      } while (0);
      kill_conn(context, conn, selstate);
      return 0;
    }
    in->bufsizebytes_read += nread;
    if (in->bufsizebytes_read == 4) {
      unsigned long len = load_32_be(in->bufsizebytes);
      if (len > 1 * 1024 * 1024) {
        kill_conn(context, conn, selstate);
        return 0;
      }
      in->bufsize = in->n_left = len;
      in->pos = 0;
      in->buf = malloc(len);
      if (in->buf == ((void *)0)) {
        kill_conn(context, conn, selstate);
        return 0;
      }
    }
  }
  return 0;
}

c_fn static krb5_boolean service_udp_read(krb5_context context, const krb5_data * realm, struct conn_state * conn, struct select_state * selstate) {
  int nread;
  nread = recv(conn->fd, conn->in.buf, conn->in.bufsize, 0);
  if (nread < 0) {
    do {
      if (context->trace_callback != ((void *)0))
        krb5int_trace(context, "UDP error receiving from {raddr}: {errno}", &conn->addr, (*__errno_location()));
    } while (0);
    kill_conn(context, conn, selstate);
    return 0;
  }
  conn->in.pos = nread;
  return 1;
}

c_fn static krb5_boolean setup_tls(krb5_context context, const krb5_data * realm, struct conn_state * conn, struct select_state * selstate) {
  krb5_error_code ret;
  krb5_boolean ok = 0;
  char * * anchors = ((void *)0);
  char * realmstr = ((void *)0);
  const char * names[4];
  if (init_tls_vtable(context) != 0 || context->tls->setup == ((void *)0))
    return 0;
  realmstr = k5memdup0(realm->data, realm->length, &ret);
  if (realmstr == ((void *)0))
    goto cleanup;
  names[0] = "realms";
  names[1] = realmstr;
  names[2] = "http_anchors";
  names[3] = ((void *)0);
  ret = profile_get_values(context->profile, names, &anchors);
  if (ret != 0 && ret != (-1429577725L))
    goto cleanup;
  if (context->tls->setup(context, conn->fd, conn->http.servername, anchors, &conn->http.tls) != 0) {
    do {
      if (context->trace_callback != ((void *)0))
        krb5int_trace(context, "HTTPS error connecting to {raddr}", &conn->addr);
    } while (0);
    goto cleanup;
  }
  ok = 1;
  cleanup:
  free(realmstr);
  profile_free_list(anchors);
  return ok;
}

c_fn static krb5_boolean service_https_write(krb5_context context, const krb5_data * realm, struct conn_state * conn, struct select_state * selstate) {
  k5_tls_status st;
  if (conn->http.tls == ((void *)0) && !setup_tls(context, realm, conn, selstate)) {
    kill_conn(context, conn, selstate);
    return 0;
  }
  st = context->tls->write(context, conn->http.tls, ((char *)(conn->out.sgp)->iov_base + 0), ((conn->out.sgbuf)->iov_len + 0));
  if (st == DONE) {
    do {
      if (context->trace_callback != ((void *)0))
        krb5int_trace(context, "Sending HTTPS request to {raddr}", &conn->addr);
    } while (0);
    cm_read(selstate, conn->fd);
    conn->state = READING;
  } else
    if (st == WANT_READ) {
      cm_read(selstate, conn->fd);
    } else
      if (st == WANT_WRITE) {
        cm_write(selstate, conn->fd);
      } else
        if (st == ERROR_TLS) {
          do {
            if (context->trace_callback != ((void *)0))
              krb5int_trace(context, "HTTPS error sending to {raddr}", &conn->addr);
          } while (0);
          kill_conn(context, conn, selstate);
        }
  return 0;
}

c_fn static krb5_boolean https_read_bytes(krb5_context context, struct conn_state * conn, struct select_state * selstate) {
  size_t bufsize;
  size_t nread;
  k5_tls_status st;
  char * tmp;
  struct incoming_message * in = &conn->in;
  for (; ; ) {
    if (in->buf == ((void *)0) || in->bufsize - in->pos < 1024) {
      bufsize = in->bufsize ? in->bufsize * 2 : 8192;
      if (bufsize > 1024 * 1024) {
        kill_conn(context, conn, selstate);
        return 0;
      }
      tmp = realloc(in->buf, bufsize);
      if (tmp == ((void *)0)) {
        kill_conn(context, conn, selstate);
        return 0;
      }
      in->buf = tmp;
      in->bufsize = bufsize;
      in->buf[in->pos] = '\x00';
    }
    st = context->tls->read(context, conn->http.tls, &in->buf[in->pos], in->bufsize - in->pos - 1, &nread);
    if (st != DATA_READ)
      break;
    in->pos += nread;
    in->buf[in->pos] = '\x00';
  }
  if (st == DONE)
    return 1;
  if (st == WANT_READ) {
    cm_read(selstate, conn->fd);
  } else
    if (st == WANT_WRITE) {
      cm_write(selstate, conn->fd);
    } else
      if (st == ERROR_TLS) {
        do {
          if (context->trace_callback != ((void *)0))
            krb5int_trace(context, "HTTPS error receiving from {raddr}", &conn->addr);
        } while (0);
        kill_conn(context, conn, selstate);
      }
  return 0;
}

c_fn static krb5_boolean service_https_read(krb5_context context, const krb5_data * realm, struct conn_state * conn, struct select_state * selstate) {
  krb5_kkdcp_message * pm = ((void *)0);
  krb5_data buf;
  const char * rep;
  struct incoming_message * in = &conn->in;
  if (!https_read_bytes(context, conn, selstate))
    return 0;
  rep = strstr(in->buf, "\x0d\x0a\x0d\x0a");
  if (rep == ((void *)0))
    goto kill_conn;
  rep += 4;
  buf = make_data((char *)rep, in->pos - (rep - in->buf));
  if (decode_krb5_kkdcp_message(&buf, &pm) != 0)
    goto kill_conn;
  if (pm->kerb_message.length < 4 || load_32_be(pm->kerb_message.data) != pm->kerb_message.length - 4) {
    goto kill_conn;
  }
  memcpy(in->buf, pm->kerb_message.data + 4, pm->kerb_message.length - 4);
  in->pos = pm->kerb_message.length - 4;
  k5_free_kkdcp_message(context, pm);
  return 1;
  kill_conn:
  do {
    if (context->trace_callback != ((void *)0))
      krb5int_trace(context, "HTTPS error: {str}", in->buf);
  } while (0);
  k5_free_kkdcp_message(context, pm);
  kill_conn(context, conn, selstate);
  return 0;
}

c_fn static krb5_boolean any_tcp_connections(struct conn_state * conns) {
  struct conn_state * state;
  for (state = conns; state != ((void *)0); state = state->next) {
    if (state->addr.transport != UDP && (state->state == READING || state->state == WRITING))
      return 1;
  }
  return 0;
}

c_fn static krb5_boolean service_fds(krb5_context context, struct select_state * selstate, time_ms interval, time_ms timeout, struct conn_state * conns, struct select_state * seltemp, const krb5_data * realm, int (*msg_handler)(krb5_context, const krb5_data *, void *), void * msg_handler_data, struct conn_state * * winner_out) {
  int e;
  int selret = 0;
  time_ms curtime;
  time_ms interval_end;
  time_ms endtime;
  struct conn_state * state;
  *winner_out = ((void *)0);
  e = get_curtime_ms(&curtime);
  if (e)
    return 1;
  interval_end = curtime + interval;
  e = 0;
  while (selstate->nfds > 0) {
    endtime = any_tcp_connections(conns) ? 0 : interval_end;
    if (timeout && (!endtime || endtime > timeout))
      endtime = timeout;
    e = cm_select_or_poll(selstate, endtime, seltemp, &selret);
    if (e == 4)
      continue;
    if (e != 0)
      break;
    if (selret == 0) {
      if (timeout && (get_curtime_ms(&curtime) || curtime >= timeout))
        return 1;
      return 0;
    }
    for (state = conns; state != ((void *)0); state = state->next) {
      int ssflags;
      if (state->fd == ((int)~0))
        continue;
      ssflags = cm_get_ssflags(seltemp, state->fd);
      if (!ssflags)
        continue;
      if (service_dispatch(context, realm, state, selstate, ssflags)) {
        int stop = 1;
        if (msg_handler != ((void *)0)) {
          krb5_data reply = make_data(state->in.buf, state->in.pos);
          if (!msg_handler(context, &reply, msg_handler_data)) {
            kill_conn(context, state, selstate);
            stop = 0;
          }
        }
        if (stop) {
          *winner_out = state;
          return 1;
        }
      }
    }
  }
  if (e != 0)
    return 1;
  return 0;
}

c_fn krb5_error_code k5_sendto(krb5_context context, const krb5_data * message, const krb5_data * realm, const struct serverlist * servers, k5_transport_strategy strategy, struct sendto_callback_info * callback_info, krb5_data * reply, struct sockaddr * remoteaddr, socklen_t * remoteaddrlen, int * server_used, int (*msg_handler)(krb5_context, const krb5_data *, void *), void * msg_handler_data) {
  int pass;
  time_ms delay;
  time_ms timeout = 0;
  krb5_error_code retval;
  struct conn_state * conns = ((void *)0);
  struct conn_state * state;
  struct conn_state * * tailptr;
  struct conn_state * next;
  struct conn_state * winner;
  size_t s;
  struct select_state * sel_state = ((void *)0);
  struct select_state * seltemp;
  char * udpbuf = ((void *)0);
  krb5_boolean done = 0;
  *reply = empty_data();
  if (context->req_timeout) {
    retval = get_curtime_ms(&timeout);
    if (retval)
      return retval;
    timeout += 1000 * context->req_timeout;
  }
  sel_state = malloc(2 * (sizeof((*sel_state))));
  if (sel_state == ((void *)0)) {
    retval = 12;
    goto cleanup;
  }
  seltemp = &sel_state[1];
  cm_init_selstate(sel_state);
  for (s = 0; s < servers->nservers && !done; s++) {
    for (tailptr = &conns; *tailptr != ((void *)0); tailptr = &(*tailptr)->next)
      ;
    retval = resolve_server(context, realm, servers, s, strategy, message, &udpbuf, &conns);
    if (retval)
      goto cleanup;
    for (state = *tailptr; state != ((void *)0) && !done; state = state->next) {
      if (state->defer)
        continue;
      if (maybe_send(context, state, message, sel_state, realm, callback_info))
        continue;
      done = service_fds(context, sel_state, 1000, timeout, conns, seltemp, realm, msg_handler, msg_handler_data, &winner);
    }
  }
  for (state = conns; state != ((void *)0) && !done; state = state->next) {
    if (!state->defer)
      continue;
    if (maybe_send(context, state, message, sel_state, realm, callback_info))
      continue;
    done = service_fds(context, sel_state, 1000, timeout, conns, seltemp, realm, msg_handler, msg_handler_data, &winner);
  }
  if (!done) {
    done = service_fds(context, sel_state, 2000, timeout, conns, seltemp, realm, msg_handler, msg_handler_data, &winner);
  }
  delay = 4000;
  for (pass = 1; pass < 3 && !done; pass++) {
    for (state = conns; state != ((void *)0) && !done; state = state->next) {
      if (maybe_send(context, state, message, sel_state, realm, callback_info))
        continue;
      done = service_fds(context, sel_state, 1000, timeout, conns, seltemp, realm, msg_handler, msg_handler_data, &winner);
      if (sel_state->nfds == 0)
        break;
    }
    if (!done) {
      done = service_fds(context, sel_state, delay, timeout, conns, seltemp, realm, msg_handler, msg_handler_data, &winner);
    }
    if (sel_state->nfds == 0)
      break;
    delay *= 2;
  }
  if (sel_state->nfds == 0 || !done || winner == ((void *)0)) {
    retval = (-1765328228L);
    goto cleanup;
  }
  *reply = make_data(winner->in.buf, winner->in.pos);
  retval = 0;
  winner->in.buf = ((void *)0);
  if (server_used != ((void *)0))
    *server_used = winner->server_index;
  if (remoteaddr != ((void *)0) && remoteaddrlen != 0 && *remoteaddrlen > 0)
    (void)getpeername(winner->fd, (__SOCKADDR_ARG){ .__sockaddr__ = remoteaddr }, remoteaddrlen);
  do {
    if (context->trace_callback != ((void *)0))
      krb5int_trace(context, "Received answer ({int} bytes) from {raddr}", reply->length, &winner->addr);
  } while (0);
  cleanup:
  for (state = conns; state != ((void *)0); state = next) {
    next = state->next;
    if (state->fd != ((int)~0)) {
      if (socktype_for_transport(state->addr.transport) == SOCK_STREAM)
        do {
          if (context->trace_callback != ((void *)0))
            krb5int_trace(context, "Terminating TCP connection to {raddr}", &state->addr);
        } while (0);
      close(state->fd);
      free_http_tls_data(context, state);
    }
    if (state->in.buf != udpbuf)
      free(state->in.buf);
    if (callback_info) {
      callback_info->pfn_cleanup(callback_info->data, &state->callback_buffer);
    }
    free(state);
  }
  if (reply->data != udpbuf)
    free(udpbuf);
  free(sel_state);
  return retval;
}

c_tu_end sourceTU

end Krb5.LibKrb5Os.SendtoKdc
