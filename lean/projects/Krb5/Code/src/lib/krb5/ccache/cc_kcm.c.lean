import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibKrb5Ccache.CcKcm

open C99

c_tu_begin sourceTU "src/lib/krb5/ccache/cc_kcm.c"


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

c_pp "extern void * memchr(const void *, int, size_t) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern void * memchr(const void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern int strncmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncmp(const char * __s1, const char * __s2, size_t __n);

c_pp "extern char * strdup(const char *) __attribute__((nothrow, malloc, nonnull(1)));"
c_proto extern char * strdup(const char * __s);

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

c_proto extern int close(int __fd);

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

c_proto int k5_os_mutex_destroy(k5_os_mutex * m);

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

c_typedef unsigned int krb5_boolean;

c_typedef krb5_int32 krb5_addrtype;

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

c_struct _krb5_address {
  krb5_magic magic;
  krb5_addrtype addrtype;
  unsigned int length;
  krb5_octet * contents;
};

c_typedef struct _krb5_address krb5_address;

c_fwd struct _krb5_context;

c_typedef struct _krb5_context * krb5_context;

c_struct _krb5_keyblock {
  krb5_magic magic;
  krb5_enctype enctype;
  unsigned int length;
  krb5_octet * contents;
};

c_typedef struct _krb5_keyblock krb5_keyblock;

c_struct _krb5_ticket_times {
  krb5_timestamp authtime;
  krb5_timestamp starttime;
  krb5_timestamp endtime;
  krb5_timestamp renew_till;
};

c_typedef struct _krb5_ticket_times krb5_ticket_times;

c_struct _krb5_authdata {
  krb5_magic magic;
  krb5_authdatatype ad_type;
  unsigned int length;
  krb5_octet * contents;
};

c_typedef struct _krb5_authdata krb5_authdata;

c_struct _krb5_creds {
  krb5_magic magic;
  krb5_principal client;
  krb5_principal server;
  krb5_keyblock keyblock;
  krb5_ticket_times times;
  krb5_boolean is_skey;
  krb5_flags ticket_flags;
  krb5_address * * addresses;
  krb5_data ticket;
  krb5_data second_ticket;
  krb5_authdata * * authdata;
};

c_typedef struct _krb5_creds krb5_creds;

c_typedef krb5_pointer krb5_cc_cursor;

c_fwd struct _krb5_ccache;

c_typedef struct _krb5_ccache * krb5_ccache;

c_fwd struct _krb5_cc_ops;

c_typedef struct _krb5_cc_ops krb5_cc_ops;

c_proto const char * krb5_cc_default_name(krb5_context context);

c_proto void krb5_free_cred_contents(krb5_context context, krb5_creds * val);

c_typedef krb5_int32 krb5_prompt_type;

c_proto void krb5_set_error_message(krb5_context ctx, krb5_error_code code, const char * fmt, ...);

c_struct _krb5_trace_info {
  const char * message;
};

c_typedef struct _krb5_trace_info krb5_trace_info;

c_typedef void (*krb5_trace_callback)(krb5_context, const krb5_trace_info *, void *);

c_typedef krb5_error_code (*krb5_pre_send_fn)(krb5_context, void *, const krb5_data *, const krb5_data *, krb5_data * *, krb5_data * *);

c_typedef krb5_error_code (*krb5_post_recv_fn)(krb5_context, void *, krb5_error_code, const krb5_data *, const krb5_data *, const krb5_data *, krb5_data * *);

c_typedef struct _profile_t * profile_t;

c_proto long profile_get_string(profile_t profile, const char * name, const char * subname, const char * subsubname, const char * def_val, char * * ret_string);

c_proto void profile_release_string(char * str);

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

c_proto void k5_buf_add_len(struct k5buf * buf, const void * data, size_t len);

c_proto void * k5_buf_get_space(struct k5buf * buf, size_t len);

c_proto int k5_buf_status(struct k5buf * buf);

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

c_typedef struct _krb5_os_context * krb5_os_context;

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

c_proto krb5_error_code krb5_get_tgs_ktypes(krb5_context arg0, krb5_const_principal arg1, krb5_enctype * * arg2);

c_proto int krb5_net_read(krb5_context arg0, int arg1, char * arg2, int arg3);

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

c_proto krb5_boolean k5_etypes_contains(const krb5_enctype * list, krb5_enctype etype);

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

c_struct _krb5_ccache {
  krb5_magic magic;
  const struct _krb5_cc_ops * ops;
  krb5_pointer data;
};

c_proto krb5_error_code k5_cc_retrieve_cred_default(krb5_context arg0, krb5_ccache arg1, krb5_flags arg2, krb5_creds * arg3, krb5_creds * arg4);

c_proto krb5_error_code k5_nonatomic_replace(krb5_context context, krb5_ccache ccache, krb5_principal princ, krb5_creds * * creds);

c_struct _k5_cc_mutex {
  k5_mutex_t lock;
  krb5_context owner;
  krb5_int32 refcount;
};

c_typedef struct _k5_cc_mutex k5_cc_mutex;

c_proto krb5_error_code k5_cc_mutex_init(k5_cc_mutex * m);

c_proto void k5_cc_mutex_lock(krb5_context context, k5_cc_mutex * m);

c_proto void k5_cc_mutex_unlock(krb5_context context, k5_cc_mutex * m);

c_proto krb5_error_code k5_unmarshal_cred(const unsigned char * data, size_t len, int version, krb5_creds * creds);

c_proto krb5_error_code k5_unmarshal_princ(const unsigned char * data, size_t len, int version, krb5_principal * princ_out);

c_proto void k5_marshal_cred(struct k5buf * buf, int version, krb5_creds * creds);

c_proto void k5_marshal_mcred(struct k5buf * buf, krb5_creds * mcred);

c_proto void k5_marshal_princ(struct k5buf * buf, int version, krb5_principal princ);

c_proto krb5_error_code k5_kcm_primary_name(krb5_context context, char * * name_out);

c_struct krb5_cc_ptcursor_s {
  const struct _krb5_cc_ops * ops;
  krb5_pointer data;
};

c_typedef struct krb5_cc_ptcursor_s * krb5_cc_ptcursor;

c_struct _krb5_cc_ops {
  krb5_magic magic;
  char * prefix;
  const char * (*get_name)(krb5_context, krb5_ccache);
  krb5_error_code (*resolve)(krb5_context, krb5_ccache *, const char *);
  krb5_error_code (*gen_new)(krb5_context, krb5_ccache *);
  krb5_error_code (*init)(krb5_context, krb5_ccache, krb5_principal);
  krb5_error_code (*destroy)(krb5_context, krb5_ccache);
  krb5_error_code (*close)(krb5_context, krb5_ccache);
  krb5_error_code (*store)(krb5_context, krb5_ccache, krb5_creds *);
  krb5_error_code (*retrieve)(krb5_context, krb5_ccache, krb5_flags, krb5_creds *, krb5_creds *);
  krb5_error_code (*get_princ)(krb5_context, krb5_ccache, krb5_principal *);
  krb5_error_code (*get_first)(krb5_context, krb5_ccache, krb5_cc_cursor *);
  krb5_error_code (*get_next)(krb5_context, krb5_ccache, krb5_cc_cursor *, krb5_creds *);
  krb5_error_code (*end_get)(krb5_context, krb5_ccache, krb5_cc_cursor *);
  krb5_error_code (*remove_cred)(krb5_context, krb5_ccache, krb5_flags, krb5_creds *);
  krb5_error_code (*set_flags)(krb5_context, krb5_ccache, krb5_flags);
  krb5_error_code (*get_flags)(krb5_context, krb5_ccache, krb5_flags *);
  krb5_error_code (*ptcursor_new)(krb5_context, krb5_cc_ptcursor *);
  krb5_error_code (*ptcursor_next)(krb5_context, krb5_cc_ptcursor, krb5_ccache *);
  krb5_error_code (*ptcursor_free)(krb5_context, krb5_cc_ptcursor *);
  krb5_error_code (*replace)(krb5_context, krb5_ccache, krb5_principal, krb5_creds * *);
  krb5_error_code (*wasdefault)(krb5_context, krb5_ccache, krb5_timestamp *);
  krb5_error_code (*lock)(krb5_context, krb5_ccache);
  krb5_error_code (*unlock)(krb5_context, krb5_ccache);
  krb5_error_code (*switch_to)(krb5_context, krb5_ccache);
};

c_enum kcm_opcode {
  KCM_OP_NOOP,
  KCM_OP_GET_NAME,
  KCM_OP_RESOLVE,
  KCM_OP_GEN_NEW,
  KCM_OP_INITIALIZE,
  KCM_OP_DESTROY,
  KCM_OP_STORE,
  KCM_OP_RETRIEVE,
  KCM_OP_GET_PRINCIPAL,
  KCM_OP_GET_CRED_UUID_LIST,
  KCM_OP_GET_CRED_BY_UUID,
  KCM_OP_REMOVE_CRED,
  KCM_OP_SET_FLAGS,
  KCM_OP_CHOWN,
  KCM_OP_CHMOD,
  KCM_OP_GET_INITIAL_TICKET,
  KCM_OP_GET_TICKET,
  KCM_OP_MOVE_CACHE,
  KCM_OP_GET_CACHE_UUID_LIST,
  KCM_OP_GET_CACHE_BY_UUID,
  KCM_OP_GET_DEFAULT_CACHE,
  KCM_OP_SET_DEFAULT_CACHE,
  KCM_OP_GET_KDC_OFFSET,
  KCM_OP_SET_KDC_OFFSET,
  KCM_OP_ADD_NTLM_CRED,
  KCM_OP_HAVE_NTLM_CRED,
  KCM_OP_DEL_NTLM_CRED,
  KCM_OP_DO_NTLM_AUTH,
  KCM_OP_GET_NTLM_USER_LIST,
  KCM_OP_MIT_EXTENSION_BASE = 13000,
  KCM_OP_GET_CRED_LIST,
  KCM_OP_REPLACE
};

c_typedef enum kcm_opcode kcm_opcode;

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

c_proto int krb5int_net_writev(krb5_context arg0, int arg1, sg_buf * arg2, int arg3);

c_global const krb5_cc_ops krb5_kcm_ops;

c_struct uuid_list {
  unsigned char * uuidbytes;
  size_t count;
  size_t pos;
};

c_struct cred_list {
  krb5_creds * creds;
  size_t count;
  size_t pos;
};

c_struct kcm_cursor {
  struct uuid_list * uuids;
  struct cred_list * creds;
};

c_struct kcmio {
  int fd;
};

c_struct kcmreq {
  struct k5buf reqbuf;
  struct k5input reply;
  void * reply_mem;
};

c_struct kcm_cache_data {
  char * residual;
  k5_cc_mutex lock;
  struct kcmio * io;
};

c_struct kcm_ptcursor {
  char * residual;
  struct uuid_list * uuids;
  struct kcmio * io;
  krb5_boolean first;
};

c_fn static inline krb5_error_code map_invalid(krb5_error_code code) {
  return (code == 22 || code == (-1765328185L)) ? (-1750600184L) : code;
}

c_fn static inline krb5_flags map_tcflags(krb5_flags mitflags) {
  krb5_flags heimflags = 0;
  if (mitflags & 1)
    heimflags |= (1U << 25);
  if (mitflags & 2)
    heimflags |= (1U << 22);
  if (mitflags & 4)
    heimflags |= (1U << 27);
  if (mitflags & 8)
    heimflags |= (1U << 26);
  if (mitflags & 16)
    heimflags |= (1U << 28);
  if (mitflags & 32)
    heimflags |= (1U << 24);
  if (mitflags & 64)
    heimflags |= (1U << 29);
  if (mitflags & 128)
    heimflags |= (1U << 23);
  if (mitflags & 256)
    heimflags |= (1U << 30);
  return heimflags;
}

c_fn static krb5_boolean unsupported_op_error(krb5_error_code code) {
  return code == (-1765328188L) || code == (-1765328191L) || code == (-1765328137L);
}

c_fn static void kcmreq_init(struct kcmreq * req, kcm_opcode opcode, krb5_ccache cache) {
  unsigned char bytes[4];
  const char * name;
  memset(req, 0, (sizeof((*req))));
  bytes[0] = 2;
  bytes[1] = 0;
  store_16_be(opcode, bytes + 2);
  k5_buf_init_dynamic(&req->reqbuf);
  k5_buf_add_len(&req->reqbuf, bytes, 4);
  if (cache != ((void *)0)) {
    name = ((struct kcm_cache_data *)cache->data)->residual;
    k5_buf_add_len(&req->reqbuf, name, strlen(name) + 1);
  }
}

c_fn static krb5_error_code kcmio_unix_socket_connect(krb5_context context, struct kcmio * io) {
  krb5_error_code ret;
  int fd = ((int)~0);
  struct sockaddr_un addr;
  char * path = ((void *)0);
  ret = profile_get_string(context->profile, "libdefaults", "kcm_socket", ((void *)0), "/var/run/.heim_org.h5l.kcm-socket", &path);
  if (ret)
    goto cleanup;
  if (strcmp(path, "-") == 0) {
    ret = (-1750600181L);
    goto cleanup;
  }
  fd = socket(1, SOCK_STREAM, 0);
  if (fd == ((int)~0)) {
    ret = (*__errno_location());
    goto cleanup;
  }
  memset(&addr, 0, (sizeof((addr))));
  addr.sun_family = 1;
  strlcpy(addr.sun_path, path, (sizeof((addr.sun_path))));
  if (socket_connect(fd, (struct sockaddr *)&addr, (sizeof((addr)))) != 0) {
    ret = ((*__errno_location()) == 2) ? (-1750600181L) : (*__errno_location());
    goto cleanup;
  }
  io->fd = fd;
  fd = ((int)~0);
  cleanup:
  if (fd != ((int)~0))
    close(fd);
  profile_release_string(path);
  return ret;
}

c_fn static krb5_error_code kcmio_unix_socket_write(krb5_context context, struct kcmio * io, void * request, size_t len) {
  char lenbytes[4];
  sg_buf sg[2];
  int ret;
  krb5_boolean reconnected = 0;
  ((&sg[0])->iov_base = (char *)(lenbytes), (&sg[0])->iov_len = ((sizeof((lenbytes)))));
  ((&sg[1])->iov_base = (char *)(request), (&sg[1])->iov_len = (len));
  store_32_be(len, lenbytes);
  for (; ; ) {
    ret = krb5int_net_writev(context, io->fd, sg, 2);
    if (ret >= 0)
      return 0;
    ret = (*__errno_location());
    if (ret != 32 || reconnected)
      return ret;
    close(io->fd);
    ret = kcmio_unix_socket_connect(context, io);
    if (ret)
      return ret;
    reconnected = 1;
  }
}

c_fn static krb5_error_code kcmio_unix_socket_read(krb5_context context, struct kcmio * io, void * * reply_out, size_t * len_out) {
  krb5_error_code code;
  char lenbytes[4];
  char codebytes[4];
  char * reply;
  size_t len;
  int st;
  *reply_out = ((void *)0);
  *len_out = 0;
  st = krb5_net_read(context, io->fd, lenbytes, 4);
  if (st != 4)
    return (st == -1) ? (*__errno_location()) : (-1765328191L);
  len = load_32_be(lenbytes);
  if (len > (10 * 1024 * 1024))
    return (-1750600182L);
  st = krb5_net_read(context, io->fd, codebytes, 4);
  if (st != 4)
    return (st == -1) ? (*__errno_location()) : (-1765328191L);
  code = load_32_be(codebytes);
  if (code != 0)
    return code;
  reply = malloc(len);
  if (reply == ((void *)0))
    return 12;
  st = krb5_net_read(context, io->fd, reply, len);
  if (st == -1 || (size_t)st != len) {
    free(reply);
    return (st < 0) ? (*__errno_location()) : (-1765328191L);
  }
  *reply_out = reply;
  *len_out = len;
  return 0;
}

c_fn static krb5_error_code kcmio_connect(krb5_context context, struct kcmio * * io_out) {
  krb5_error_code ret;
  struct kcmio * io;
  *io_out = ((void *)0);
  io = calloc(1, (sizeof((*io))));
  if (io == ((void *)0))
    return 12;
  io->fd = ((int)~0);
  ret = 22;
  if (ret)
    ret = kcmio_unix_socket_connect(context, io);
  if (ret) {
    free(io);
    return ret;
  }
  *io_out = io;
  return 0;
}

c_fn static krb5_error_code kcmio_call(krb5_context context, struct kcmio * io, struct kcmreq * req) {
  krb5_error_code ret;
  size_t reply_len = 0;
  if (k5_buf_status(&req->reqbuf) != 0)
    return 12;
  if (io->fd != ((int)~0)) {
    ret = kcmio_unix_socket_write(context, io, req->reqbuf.data, req->reqbuf.len);
    if (ret)
      return ret;
    ret = kcmio_unix_socket_read(context, io, &req->reply_mem, &reply_len);
    if (ret)
      return ret;
  } else {
    ret = 22;
    if (ret)
      return ret;
  }
  k5_input_init(&req->reply, req->reply_mem, reply_len);
  ret = k5_input_get_uint32_be(&req->reply);
  return req->reply.status ? (-1750600184L) : ret;
}

c_fn static void kcmio_close(struct kcmio * io) {
  if (io != ((void *)0)) {
    ;
    if (io->fd != ((int)~0))
      close(io->fd);
    free(io);
  }
}

c_fn static krb5_error_code kcmreq_get_name(struct kcmreq * req, const char * * name_out) {
  const unsigned char * end;
  struct k5input * in = &req->reply;
  *name_out = ((void *)0);
  end = (const void *)(memchr(in->ptr, '\x00', in->len));
  if (end == ((void *)0))
    return (-1750600184L);
  *name_out = (const char *)in->ptr;
  (void)k5_input_get_bytes(in, end + 1 - in->ptr);
  return 0;
}

c_fn static krb5_error_code kcmreq_get_uuid_list(struct kcmreq * req, struct uuid_list * * uuids_out) {
  struct uuid_list * uuids;
  *uuids_out = ((void *)0);
  if (req->reply.len % 16 != 0)
    return (-1750600184L);
  uuids = malloc((sizeof((*uuids))));
  if (uuids == ((void *)0))
    return 12;
  uuids->count = req->reply.len / 16;
  uuids->pos = 0;
  if (req->reply.len > 0) {
    uuids->uuidbytes = malloc(req->reply.len);
    if (uuids->uuidbytes == ((void *)0)) {
      free(uuids);
      return 12;
    }
    memcpy(uuids->uuidbytes, req->reply.ptr, req->reply.len);
    (void)k5_input_get_bytes(&req->reply, req->reply.len);
  } else {
    uuids->uuidbytes = ((void *)0);
  }
  *uuids_out = uuids;
  return 0;
}

c_fn static void free_uuid_list(struct uuid_list * uuids) {
  if (uuids != ((void *)0))
    free(uuids->uuidbytes);
  free(uuids);
}

c_fn static void free_cred_list(struct cred_list * list) {
  size_t i;
  if (list == ((void *)0))
    return;
  for (i = list->pos; i < list->count; i++)
    krb5_free_cred_contents(((void *)0), &list->creds[i]);
  free(list->creds);
  free(list);
}

c_fn static krb5_error_code kcmreq_get_cred_list(struct kcmreq * req, struct cred_list * * creds_out) {
  struct cred_list * list;
  const unsigned char * data;
  krb5_error_code ret = 0;
  size_t count;
  size_t len;
  size_t i;
  *creds_out = ((void *)0);
  count = k5_input_get_uint32_be(&req->reply);
  if (count > req->reply.len / 4)
    return (-1750600184L);
  list = malloc((sizeof((*list))));
  if (list == ((void *)0))
    return 12;
  list->creds = ((void *)0);
  list->count = count;
  list->pos = 0;
  list->creds = k5calloc(count, (sizeof((*list->creds))), &ret);
  if (list->creds == ((void *)0)) {
    free(list);
    return ret;
  }
  for (i = 0; i < count; i++) {
    len = k5_input_get_uint32_be(&req->reply);
    data = k5_input_get_bytes(&req->reply, len);
    if (data == ((void *)0))
      break;
    ret = k5_unmarshal_cred(data, len, 4, &list->creds[i]);
    if (ret)
      break;
  }
  if (i < count) {
    free_cred_list(list);
    return (ret == 12) ? 12 : (-1750600184L);
  }
  *creds_out = list;
  return 0;
}

c_fn static void kcmreq_free(struct kcmreq * req) {
  k5_buf_free(&req->reqbuf);
  free(req->reply_mem);
}

c_fn static krb5_error_code make_cache(krb5_context context, const char * residual, struct kcmio * io, krb5_ccache * cache_out) {
  krb5_error_code ret;
  krb5_ccache cache = ((void *)0);
  struct kcm_cache_data * data = ((void *)0);
  char * residual_copy = ((void *)0);
  *cache_out = ((void *)0);
  if (io == ((void *)0)) {
    ret = kcmio_connect(context, &io);
    if (ret)
      return ret;
  }
  cache = malloc((sizeof((*cache))));
  if (cache == ((void *)0))
    goto oom;
  data = calloc(1, (sizeof((*data))));
  if (data == ((void *)0))
    goto oom;
  residual_copy = strdup(residual);
  if (residual_copy == ((void *)0))
    goto oom;
  if (k5_cc_mutex_init(&data->lock) != 0)
    goto oom;
  data->residual = residual_copy;
  data->io = io;
  cache->ops = &krb5_kcm_ops;
  cache->data = data;
  cache->magic = (-1760647380L);
  *cache_out = cache;
  return 0;
  oom:
  free(cache);
  free(data);
  free(residual_copy);
  kcmio_close(io);
  return 12;
}

c_fn static krb5_error_code cache_call(krb5_context context, krb5_ccache cache, struct kcmreq * req) {
  krb5_error_code ret;
  struct kcm_cache_data * data = cache->data;
  k5_cc_mutex_lock(context, &data->lock);
  ret = kcmio_call(context, data->io, req);
  k5_cc_mutex_unlock(context, &data->lock);
  return ret;
}

c_fn static void get_kdc_offset(krb5_context context, krb5_ccache cache) {
  struct kcmreq req = { { K5BUF_ERROR, 0, 0, 0 }, { 0 }, 0 };
  int32_t time_offset;
  kcmreq_init(&req, KCM_OP_GET_KDC_OFFSET, cache);
  if (cache_call(context, cache, &req) != 0)
    goto cleanup;
  time_offset = k5_input_get_uint32_be(&req.reply);
  if (req.reply.status)
    goto cleanup;
  context->os_context.time_offset = time_offset;
  context->os_context.usec_offset = 0;
  context->os_context.os_flags &= ~2;
  context->os_context.os_flags |= 1;
  cleanup:
  kcmreq_free(&req);
}

c_fn static void set_kdc_offset(krb5_context context, krb5_ccache cache) {
  struct kcmreq req;
  if (context->os_context.os_flags & 1) {
    kcmreq_init(&req, KCM_OP_SET_KDC_OFFSET, cache);
    k5_buf_add_uint32_be(&req.reqbuf, context->os_context.time_offset);
    (void)cache_call(context, cache, &req);
    kcmreq_free(&req);
  }
}

c_fn static const char * kcm_get_name(krb5_context context, krb5_ccache cache) {
  return ((struct kcm_cache_data *)cache->data)->residual;
}

c_fn static krb5_error_code get_primary_name(krb5_context context, struct kcmreq * req, struct kcmio * io, const char * * name_out) {
  krb5_error_code ret;
  *name_out = ((void *)0);
  kcmreq_init(req, KCM_OP_GET_DEFAULT_CACHE, ((void *)0));
  ret = kcmio_call(context, io, req);
  if (ret)
    return ret;
  return kcmreq_get_name(req, name_out);
}

c_fn static krb5_error_code kcm_resolve(krb5_context context, krb5_ccache * cache_out, const char * residual) {
  krb5_error_code ret;
  struct kcmreq req = { { K5BUF_ERROR, 0, 0, 0 }, { 0 }, 0 };
  struct kcmio * io = ((void *)0);
  const char * defname = ((void *)0);
  *cache_out = ((void *)0);
  ret = kcmio_connect(context, &io);
  if (ret)
    goto cleanup;
  if (*residual == '\x00') {
    ret = get_primary_name(context, &req, io, &defname);
    if (ret)
      goto cleanup;
    residual = defname;
  }
  ret = make_cache(context, residual, io, cache_out);
  io = ((void *)0);
  cleanup:
  kcmio_close(io);
  kcmreq_free(&req);
  return ret;
}

c_fn krb5_error_code k5_kcm_primary_name(krb5_context context, char * * name_out) {
  krb5_error_code ret;
  struct kcmreq req = { { K5BUF_ERROR, 0, 0, 0 }, { 0 }, 0 };
  struct kcmio * io = ((void *)0);
  const char * name;
  *name_out = ((void *)0);
  ret = kcmio_connect(context, &io);
  if (ret)
    goto cleanup;
  ret = get_primary_name(context, &req, io, &name);
  if (ret)
    goto cleanup;
  *name_out = strdup(name);
  ret = (*name_out == ((void *)0)) ? 12 : 0;
  cleanup:
  kcmio_close(io);
  kcmreq_free(&req);
  return ret;
}

c_fn static krb5_error_code kcm_gen_new(krb5_context context, krb5_ccache * cache_out) {
  krb5_error_code ret;
  struct kcmreq req = { { K5BUF_ERROR, 0, 0, 0 }, { 0 }, 0 };
  struct kcmio * io = ((void *)0);
  const char * name;
  *cache_out = ((void *)0);
  ret = kcmio_connect(context, &io);
  if (ret)
    goto cleanup;
  kcmreq_init(&req, KCM_OP_GEN_NEW, ((void *)0));
  ret = kcmio_call(context, io, &req);
  if (ret)
    goto cleanup;
  ret = kcmreq_get_name(&req, &name);
  if (ret)
    goto cleanup;
  ret = make_cache(context, name, io, cache_out);
  io = ((void *)0);
  cleanup:
  kcmreq_free(&req);
  kcmio_close(io);
  return ret;
}

c_fn static krb5_error_code kcm_initialize(krb5_context context, krb5_ccache cache, krb5_principal princ) {
  krb5_error_code ret;
  struct kcmreq req;
  kcmreq_init(&req, KCM_OP_INITIALIZE, cache);
  k5_marshal_princ(&req.reqbuf, 4, princ);
  ret = cache_call(context, cache, &req);
  kcmreq_free(&req);
  set_kdc_offset(context, cache);
  return ret;
}

c_fn static krb5_error_code kcm_close(krb5_context context, krb5_ccache cache) {
  struct kcm_cache_data * data = cache->data;
  (k5_os_mutex_destroy(&(&data->lock)->lock));
  ;
  kcmio_close(data->io);
  free(data->residual);
  free(data);
  free(cache);
  return 0;
}

c_fn static krb5_error_code kcm_destroy(krb5_context context, krb5_ccache cache) {
  krb5_error_code ret;
  struct kcmreq req;
  kcmreq_init(&req, KCM_OP_DESTROY, cache);
  ret = cache_call(context, cache, &req);
  kcmreq_free(&req);
  (void)kcm_close(context, cache);
  return ret;
}

c_fn static krb5_error_code kcm_store(krb5_context context, krb5_ccache cache, krb5_creds * cred) {
  krb5_error_code ret;
  struct kcmreq req;
  kcmreq_init(&req, KCM_OP_STORE, cache);
  k5_marshal_cred(&req.reqbuf, 4, cred);
  ret = cache_call(context, cache, &req);
  kcmreq_free(&req);
  return ret;
}

c_fn static krb5_error_code kcm_retrieve(krb5_context context, krb5_ccache cache, krb5_flags flags, krb5_creds * mcred, krb5_creds * cred_out) {
  krb5_error_code ret;
  struct kcmreq req = { { K5BUF_ERROR, 0, 0, 0 }, { 0 }, 0 };
  krb5_creds cred;
  krb5_enctype * enctypes = ((void *)0);
  memset(&cred, 0, (sizeof((cred))));
  kcmreq_init(&req, KCM_OP_RETRIEVE, cache);
  k5_buf_add_uint32_be(&req.reqbuf, map_tcflags(flags) | (1U << 0));
  k5_marshal_mcred(&req.reqbuf, mcred);
  ret = cache_call(context, cache, &req);
  if (unsupported_op_error(ret)) {
    ret = k5_cc_retrieve_cred_default(context, cache, flags, mcred, cred_out);
    goto cleanup;
  }
  if (ret)
    goto cleanup;
  ret = k5_unmarshal_cred(req.reply.ptr, req.reply.len, 4, &cred);
  if (ret)
    goto cleanup;
  if (flags & 512) {
    ret = krb5_get_tgs_ktypes(context, cred.server, &enctypes);
    if (ret)
      goto cleanup;
    if (!k5_etypes_contains(enctypes, cred.keyblock.enctype)) {
      ret = k5_cc_retrieve_cred_default(context, cache, flags, mcred, cred_out);
      goto cleanup;
    }
  }
  *cred_out = cred;
  memset(&cred, 0, (sizeof((cred))));
  cleanup:
  kcmreq_free(&req);
  krb5_free_cred_contents(context, &cred);
  free(enctypes);
  return (ret == (-1765328242L)) ? (-1765328243L) : map_invalid(ret);
}

c_fn static krb5_error_code kcm_get_princ(krb5_context context, krb5_ccache cache, krb5_principal * princ_out) {
  krb5_error_code ret;
  struct kcmreq req;
  struct kcm_cache_data * data = cache->data;
  kcmreq_init(&req, KCM_OP_GET_PRINCIPAL, cache);
  ret = cache_call(context, cache, &req);
  if (!ret && req.reply.len == 0)
    ret = (-1765328189L);
  if (ret == (-1765328189L)) {
    krb5_set_error_message(context, ret, dcgettext("mit-krb5", "Credentials cache 'KCM:%s' not found", 5), data->residual);
  }
  if (!ret)
    ret = k5_unmarshal_princ(req.reply.ptr, req.reply.len, 4, princ_out);
  kcmreq_free(&req);
  return map_invalid(ret);
}

c_fn static krb5_error_code kcm_start_seq_get(krb5_context context, krb5_ccache cache, krb5_cc_cursor * cursor_out) {
  krb5_error_code ret;
  struct kcmreq req = { { K5BUF_ERROR, 0, 0, 0 }, { 0 }, 0 };
  struct uuid_list * uuids = ((void *)0);
  struct cred_list * creds = ((void *)0);
  struct kcm_cursor * cursor;
  *cursor_out = ((void *)0);
  get_kdc_offset(context, cache);
  kcmreq_init(&req, KCM_OP_GET_CRED_LIST, cache);
  ret = cache_call(context, cache, &req);
  if (ret == 0) {
    ret = kcmreq_get_cred_list(&req, &creds);
    if (ret)
      goto cleanup;
  } else
    if (unsupported_op_error(ret)) {
      kcmreq_free(&req);
      kcmreq_init(&req, KCM_OP_GET_CRED_UUID_LIST, cache);
      ret = cache_call(context, cache, &req);
      if (ret)
        goto cleanup;
      ret = kcmreq_get_uuid_list(&req, &uuids);
      if (ret)
        goto cleanup;
    } else {
      goto cleanup;
    }
  cursor = k5alloc((sizeof((*cursor))), &ret);
  if (cursor == ((void *)0))
    goto cleanup;
  cursor->uuids = uuids;
  uuids = ((void *)0);
  cursor->creds = creds;
  creds = ((void *)0);
  *cursor_out = (krb5_cc_cursor)cursor;
  cleanup:
  free_cred_list(creds);
  free_uuid_list(uuids);
  kcmreq_free(&req);
  return ret;
}

c_fn static krb5_error_code next_cred_by_uuid(krb5_context context, krb5_ccache cache, struct uuid_list * uuids, krb5_creds * cred_out) {
  krb5_error_code ret;
  struct kcmreq req;
  memset(cred_out, 0, (sizeof((*cred_out))));
  if (uuids->pos >= uuids->count)
    return (-1765328242L);
  kcmreq_init(&req, KCM_OP_GET_CRED_BY_UUID, cache);
  k5_buf_add_len(&req.reqbuf, uuids->uuidbytes + (uuids->pos * 16), 16);
  uuids->pos++;
  ret = cache_call(context, cache, &req);
  if (!ret)
    ret = k5_unmarshal_cred(req.reply.ptr, req.reply.len, 4, cred_out);
  kcmreq_free(&req);
  return map_invalid(ret);
}

c_fn static krb5_error_code kcm_next_cred(krb5_context context, krb5_ccache cache, krb5_cc_cursor * cursor, krb5_creds * cred_out) {
  struct kcm_cursor * c = (struct kcm_cursor *)*cursor;
  struct cred_list * list;
  if (c->uuids != ((void *)0))
    return next_cred_by_uuid(context, cache, c->uuids, cred_out);
  list = c->creds;
  if (list->pos >= list->count)
    return (-1765328242L);
  *cred_out = list->creds[list->pos];
  memset(&list->creds[list->pos], 0, (sizeof((*list->creds))));
  list->pos++;
  return 0;
}

c_fn static krb5_error_code kcm_end_seq_get(krb5_context context, krb5_ccache cache, krb5_cc_cursor * cursor) {
  struct kcm_cursor * c = *cursor;
  if (c == ((void *)0))
    return 0;
  free_uuid_list(c->uuids);
  free_cred_list(c->creds);
  free(c);
  *cursor = ((void *)0);
  return 0;
}

c_fn static krb5_error_code kcm_remove_cred(krb5_context context, krb5_ccache cache, krb5_flags flags, krb5_creds * mcred) {
  krb5_error_code ret;
  struct kcmreq req;
  kcmreq_init(&req, KCM_OP_REMOVE_CRED, cache);
  k5_buf_add_uint32_be(&req.reqbuf, map_tcflags(flags));
  k5_marshal_mcred(&req.reqbuf, mcred);
  ret = cache_call(context, cache, &req);
  kcmreq_free(&req);
  return ret;
}

c_fn static krb5_error_code kcm_set_flags(krb5_context context, krb5_ccache cache, krb5_flags flags) {
  return 0;
}

c_fn static krb5_error_code kcm_get_flags(krb5_context context, krb5_ccache cache, krb5_flags * flags_out) {
  *flags_out = 0;
  return 0;
}

c_fn static krb5_error_code make_ptcursor(const char * residual, struct uuid_list * uuids, struct kcmio * io, krb5_cc_ptcursor * cursor_out) {
  krb5_cc_ptcursor cursor = ((void *)0);
  struct kcm_ptcursor * data = ((void *)0);
  char * residual_copy = ((void *)0);
  *cursor_out = ((void *)0);
  if (residual != ((void *)0)) {
    residual_copy = strdup(residual);
    if (residual_copy == ((void *)0))
      goto oom;
  }
  cursor = malloc((sizeof((*cursor))));
  if (cursor == ((void *)0))
    goto oom;
  data = malloc((sizeof((*data))));
  if (data == ((void *)0))
    goto oom;
  data->residual = residual_copy;
  data->uuids = uuids;
  data->io = io;
  data->first = 1;
  cursor->ops = &krb5_kcm_ops;
  cursor->data = data;
  *cursor_out = cursor;
  return 0;
  oom:
  kcmio_close(io);
  free_uuid_list(uuids);
  free(residual_copy);
  free(data);
  free(cursor);
  return 12;
}

c_fn static krb5_error_code kcm_ptcursor_new(krb5_context context, krb5_cc_ptcursor * cursor_out) {
  krb5_error_code ret;
  struct kcmreq req = { { K5BUF_ERROR, 0, 0, 0 }, { 0 }, 0 };
  struct kcmio * io = ((void *)0);
  struct uuid_list * uuids = ((void *)0);
  const char * defname;
  const char * primary;
  *cursor_out = ((void *)0);
  defname = krb5_cc_default_name(context);
  if (defname == ((void *)0) || strncmp(defname, "KCM:", 4) != 0)
    return make_ptcursor(((void *)0), ((void *)0), ((void *)0), cursor_out);
  ret = kcmio_connect(context, &io);
  if (ret)
    return ret;
  if (strlen(defname) > 4)
    return make_ptcursor(defname + 4, ((void *)0), io, cursor_out);
  kcmreq_init(&req, KCM_OP_GET_CACHE_UUID_LIST, ((void *)0));
  ret = kcmio_call(context, io, &req);
  if (ret == (-1765328189L)) {
    ret = make_ptcursor(((void *)0), ((void *)0), ((void *)0), cursor_out);
    goto cleanup;
  }
  if (ret)
    goto cleanup;
  ret = kcmreq_get_uuid_list(&req, &uuids);
  if (ret)
    goto cleanup;
  kcmreq_free(&req);
  kcmreq_init(&req, KCM_OP_GET_DEFAULT_CACHE, ((void *)0));
  ret = kcmio_call(context, io, &req);
  if (ret)
    goto cleanup;
  ret = kcmreq_get_name(&req, &primary);
  if (ret)
    goto cleanup;
  ret = make_ptcursor(primary, uuids, io, cursor_out);
  uuids = ((void *)0);
  io = ((void *)0);
  cleanup:
  free_uuid_list(uuids);
  kcmio_close(io);
  kcmreq_free(&req);
  return ret;
}

c_fn static krb5_boolean name_exists(krb5_context context, struct kcmio * io, const char * name) {
  krb5_error_code ret;
  struct kcmreq req;
  kcmreq_init(&req, KCM_OP_GET_PRINCIPAL, ((void *)0));
  k5_buf_add_len(&req.reqbuf, name, strlen(name) + 1);
  ret = kcmio_call(context, io, &req);
  kcmreq_free(&req);
  return ret == 0;
}

c_fn static krb5_error_code kcm_ptcursor_next(krb5_context context, krb5_cc_ptcursor cursor, krb5_ccache * cache_out) {
  krb5_error_code ret = 0;
  struct kcmreq req = { { K5BUF_ERROR, 0, 0, 0 }, { 0 }, 0 };
  struct kcm_ptcursor * data = cursor->data;
  struct uuid_list * uuids;
  const unsigned char * id;
  const char * name;
  *cache_out = ((void *)0);
  if (data->first && data->residual != ((void *)0)) {
    data->first = 0;
    if (name_exists(context, data->io, data->residual))
      return make_cache(context, data->residual, ((void *)0), cache_out);
  }
  uuids = data->uuids;
  if (uuids == ((void *)0))
    return 0;
  while (uuids->pos < uuids->count) {
    id = &uuids->uuidbytes[16 * uuids->pos++];
    kcmreq_free(&req);
    kcmreq_init(&req, KCM_OP_GET_CACHE_BY_UUID, ((void *)0));
    k5_buf_add_len(&req.reqbuf, id, 16);
    ret = kcmio_call(context, data->io, &req);
    if (ret == (-1765328242L) || ret == (-1765328189L)) {
      ret = 0;
      continue;
    }
    if (ret)
      goto cleanup;
    ret = kcmreq_get_name(&req, &name);
    if (ret)
      goto cleanup;
    if (strcmp(name, data->residual) == 0)
      continue;
    ret = make_cache(context, name, ((void *)0), cache_out);
    break;
  }
  cleanup:
  kcmreq_free(&req);
  return ret;
}

c_fn static krb5_error_code kcm_ptcursor_free(krb5_context context, krb5_cc_ptcursor * cursor) {
  struct kcm_ptcursor * data = (*cursor)->data;
  free(data->residual);
  free_uuid_list(data->uuids);
  kcmio_close(data->io);
  free(data);
  free(*cursor);
  *cursor = ((void *)0);
  return 0;
}

c_fn static krb5_error_code kcm_replace(krb5_context context, krb5_ccache cache, krb5_principal princ, krb5_creds * * creds) {
  krb5_error_code ret;
  struct kcmreq req = { { K5BUF_ERROR, 0, 0, 0 }, { 0 }, 0 };
  size_t pos;
  uint8_t * lenptr;
  int ncreds;
  int i;
  krb5_os_context octx = &context->os_context;
  int32_t offset;
  kcmreq_init(&req, KCM_OP_REPLACE, cache);
  offset = (octx->os_flags & 1) ? octx->time_offset : 0;
  k5_buf_add_uint32_be(&req.reqbuf, offset);
  k5_marshal_princ(&req.reqbuf, 4, princ);
  for (ncreds = 0; creds[ncreds] != ((void *)0); ncreds++)
    ;
  k5_buf_add_uint32_be(&req.reqbuf, ncreds);
  for (i = 0; creds[i] != ((void *)0); i++) {
    pos = req.reqbuf.len;
    k5_buf_add_uint32_be(&req.reqbuf, 0);
    k5_marshal_cred(&req.reqbuf, 4, creds[i]);
    if (k5_buf_status(&req.reqbuf) == 0) {
      lenptr = (uint8_t *)req.reqbuf.data + pos;
      store_32_be(req.reqbuf.len - (pos + 4), lenptr);
    }
  }
  ret = cache_call(context, cache, &req);
  kcmreq_free(&req);
  if (unsupported_op_error(ret))
    return k5_nonatomic_replace(context, cache, princ, creds);
  return ret;
}

c_fn static krb5_error_code kcm_lock(krb5_context context, krb5_ccache cache) {
  k5_cc_mutex_lock(context, &((struct kcm_cache_data *)cache->data)->lock);
  return 0;
}

c_fn static krb5_error_code kcm_unlock(krb5_context context, krb5_ccache cache) {
  k5_cc_mutex_unlock(context, &((struct kcm_cache_data *)cache->data)->lock);
  return 0;
}

c_fn static krb5_error_code kcm_switch_to(krb5_context context, krb5_ccache cache) {
  krb5_error_code ret;
  struct kcmreq req;
  kcmreq_init(&req, KCM_OP_SET_DEFAULT_CACHE, cache);
  ret = cache_call(context, cache, &req);
  kcmreq_free(&req);
  return ret;
}

c_global const krb5_cc_ops krb5_kcm_ops = {
  0, "KCM", kcm_get_name, kcm_resolve, kcm_gen_new, kcm_initialize, kcm_destroy, kcm_close,
  kcm_store, kcm_retrieve, kcm_get_princ, kcm_start_seq_get, kcm_next_cred, kcm_end_seq_get, kcm_remove_cred, kcm_set_flags,
  kcm_get_flags, kcm_ptcursor_new, kcm_ptcursor_next, kcm_ptcursor_free, kcm_replace, ((void *)0), kcm_lock, kcm_unlock,
  kcm_switch_to
};

c_tu_end sourceTU

end Krb5.LibKrb5Ccache.CcKcm
