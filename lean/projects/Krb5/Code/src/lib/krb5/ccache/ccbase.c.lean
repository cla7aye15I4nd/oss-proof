import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibKrb5Ccache.Ccbase

open C99

c_tu_begin sourceTU "src/lib/krb5/ccache/ccbase.c"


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

c_enum {
  PTHREAD_MUTEX_TIMED_NP,
  PTHREAD_MUTEX_RECURSIVE_NP,
  PTHREAD_MUTEX_ERRORCHECK_NP,
  PTHREAD_MUTEX_ADAPTIVE_NP,
  PTHREAD_MUTEX_NORMAL = 0,
  PTHREAD_MUTEX_RECURSIVE = 1,
  PTHREAD_MUTEX_ERRORCHECK = 2,
  PTHREAD_MUTEX_DEFAULT = 0,
  PTHREAD_MUTEX_FAST_NP = 0
};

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

c_proto krb5_error_code krb5_cc_initialize(krb5_context context, krb5_ccache cache, krb5_principal principal);

c_proto krb5_error_code krb5_cc_destroy(krb5_context context, krb5_ccache cache);

c_proto krb5_error_code krb5_cc_store_cred(krb5_context context, krb5_ccache cache, krb5_creds * creds);

c_proto krb5_error_code krb5_cc_get_principal(krb5_context context, krb5_ccache cache, krb5_principal * principal);

c_proto krb5_error_code krb5_cc_start_seq_get(krb5_context context, krb5_ccache cache, krb5_cc_cursor * cursor);

c_proto krb5_error_code krb5_cc_next_cred(krb5_context context, krb5_ccache cache, krb5_cc_cursor * cursor, krb5_creds * creds);

c_proto krb5_error_code krb5_cc_end_seq_get(krb5_context context, krb5_ccache cache, krb5_cc_cursor * cursor);

c_proto krb5_error_code krb5_cc_move(krb5_context context, krb5_ccache src, krb5_ccache dst);

c_proto krb5_error_code krb5_cc_new_unique(krb5_context context, const char * type, const char * hint, krb5_ccache * id);

c_proto void krb5_free_tgt_creds(krb5_context context, krb5_creds * * tgts);

c_proto krb5_error_code krb5_cc_resolve(krb5_context context, const char * name, krb5_ccache * cache);

c_proto krb5_error_code krb5_cc_dup(krb5_context context, krb5_ccache in, krb5_ccache * out);

c_proto krb5_boolean krb5_cc_support_switch(krb5_context context, const char * type);

c_proto void krb5_free_principal(krb5_context context, krb5_principal val);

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

c_proto krb5_error_code krb5_cc_register(krb5_context arg0, const krb5_cc_ops * arg1, krb5_boolean arg2);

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

c_global extern const krb5_cc_ops krb5_cc_file_ops;

c_struct _krb5_ccache {
  krb5_magic magic;
  const struct _krb5_cc_ops * ops;
  krb5_pointer data;
};

c_proto int krb5int_cc_initialize(void);

c_proto void krb5int_cc_finalize(void);

c_proto krb5_error_code k5_nonatomic_replace(krb5_context context, krb5_ccache ccache, krb5_principal princ, krb5_creds * * creds);

c_fwd struct krb5_cc_typecursor;

c_typedef struct krb5_cc_typecursor * krb5_cc_typecursor;

c_proto krb5_error_code krb5int_cc_typecursor_new(krb5_context context, krb5_cc_typecursor * cursor);

c_proto krb5_error_code krb5int_cc_typecursor_next(krb5_context context, krb5_cc_typecursor cursor, const struct _krb5_cc_ops * * ops);

c_proto krb5_error_code krb5int_cc_typecursor_free(krb5_context context, krb5_cc_typecursor * cursor);

c_struct _k5_cc_mutex {
  k5_mutex_t lock;
  krb5_context owner;
  krb5_int32 refcount;
};

c_typedef struct _k5_cc_mutex k5_cc_mutex;

c_proto krb5_error_code k5_cc_mutex_init(k5_cc_mutex * m);

c_proto krb5_error_code k5_cc_mutex_finish_init(k5_cc_mutex * m);

c_proto void k5_cc_mutex_assert_locked(krb5_context context, k5_cc_mutex * m);

c_proto void k5_cc_mutex_assert_unlocked(krb5_context context, k5_cc_mutex * m);

c_proto void k5_cc_mutex_lock(krb5_context context, k5_cc_mutex * m);

c_proto void k5_cc_mutex_unlock(krb5_context context, k5_cc_mutex * m);

c_global extern k5_cc_mutex krb5int_mcc_mutex;

c_global extern k5_cc_mutex krb5int_cc_file_mutex;

c_proto krb5_error_code k5_cccol_lock(krb5_context context);

c_proto krb5_error_code k5_cccol_unlock(krb5_context context);

c_proto void k5_cc_mutex_force_unlock(k5_cc_mutex * m);

c_proto void k5_cccol_force_unlock(void);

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

c_global extern const krb5_cc_ops * krb5_cc_dfl_ops;

c_struct krb5_cc_typelist {
  const krb5_cc_ops * ops;
  struct krb5_cc_typelist * next;
};

c_struct krb5_cc_typecursor {
  struct krb5_cc_typelist * tptr;
};

c_global extern const krb5_cc_ops krb5_mcc_ops;

c_global static struct krb5_cc_typelist cc_mcc_entry = { &krb5_mcc_ops, ((void *)0) };

c_global static struct krb5_cc_typelist cc_fcc_entry = { &krb5_cc_file_ops, &cc_mcc_entry };

c_global extern const krb5_cc_ops krb5_dcc_ops;

c_global static struct krb5_cc_typelist cc_dcc_entry = { &krb5_dcc_ops, &cc_fcc_entry };

c_global extern const krb5_cc_ops krb5_kcm_ops;

c_global static struct krb5_cc_typelist cc_kcm_entry = { &krb5_kcm_ops, &cc_dcc_entry };

c_global static struct krb5_cc_typelist * cc_typehead = (&cc_kcm_entry);

c_global static k5_mutex_t cc_typelist_lock = { .__data = { 0, 0, 0, 0, PTHREAD_MUTEX_TIMED_NP, 0, 0, { ((void *)0), ((void *)0) } } };

c_global static k5_cc_mutex cccol_lock = { { .__data = { 0, 0, 0, 0, PTHREAD_MUTEX_TIMED_NP, 0, 0, { ((void *)0), ((void *)0) } } }, ((void *)0), 0 };

c_proto static krb5_error_code krb5int_cc_getops(krb5_context arg0, const char * arg1, const krb5_cc_ops * * arg2);

c_fn int krb5int_cc_initialize(void) {
  int err;
  err = k5_cc_mutex_finish_init(&cccol_lock);
  if (err)
    return err;
  err = k5_cc_mutex_finish_init(&krb5int_mcc_mutex);
  if (err)
    return err;
  err = k5_mutex_finish_init(&cc_typelist_lock);
  if (err)
    return err;
  err = k5_cc_mutex_finish_init(&krb5int_cc_file_mutex);
  if (err)
    return err;
  return 0;
}

c_fn void krb5int_cc_finalize(void) {
  struct krb5_cc_typelist * t;
  struct krb5_cc_typelist * t_next;
  k5_cccol_force_unlock();
  (k5_os_mutex_destroy(&(&cccol_lock)->lock));
  ;
  (k5_os_mutex_destroy(&cc_typelist_lock));
  (k5_os_mutex_destroy(&(&krb5int_cc_file_mutex)->lock));
  ;
  (k5_os_mutex_destroy(&(&krb5int_mcc_mutex)->lock));
  ;
  for (t = cc_typehead; t != (&cc_kcm_entry); t = t_next) {
    t_next = t->next;
    free(t);
  }
}

c_fn krb5_error_code krb5_cc_register(krb5_context context, const krb5_cc_ops * ops, krb5_boolean override) {
  struct krb5_cc_typelist * t;
  k5_mutex_lock(&cc_typelist_lock);
  for (t = cc_typehead; t && strcmp(t->ops->prefix, ops->prefix); t = t->next)
    ;
  if (t) {
    if (override) {
      t->ops = ops;
      k5_mutex_unlock(&cc_typelist_lock);
      return 0;
    } else {
      k5_mutex_unlock(&cc_typelist_lock);
      return (-1765328193L);
    }
  }
  if (!(t = (struct krb5_cc_typelist *)malloc((sizeof((*t)))))) {
    k5_mutex_unlock(&cc_typelist_lock);
    return 12;
  }
  t->next = cc_typehead;
  t->ops = ops;
  cc_typehead = t;
  k5_mutex_unlock(&cc_typelist_lock);
  return 0;
}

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

c_fn krb5_error_code krb5_cc_resolve(krb5_context context, const char * name, krb5_ccache * cache) {
  char * pfx;
  const char * cp;
  const char * resid;
  unsigned int pfxlen;
  krb5_error_code err;
  const krb5_cc_ops * ops;
  if (name == ((void *)0))
    return (-1765328245L);
  pfx = ((void *)0);
  cp = (const char *)(strchr(name, ':'));
  if (!cp) {
    if (krb5_cc_dfl_ops)
      return (*krb5_cc_dfl_ops->resolve)(context, cache, name);
    else
      return (-1765328245L);
  }
  pfxlen = cp - name;
  if (pfxlen == 1 && ((*__ctype_b_loc())[(int)(((unsigned char)name[0]))] & (unsigned short)_ISalpha)) {
    pfx = strdup("FILE");
    if (!pfx)
      return 12;
    resid = name;
  } else {
    resid = name + pfxlen + 1;
    pfx = k5memdup0(name, pfxlen, &err);
    if (pfx == ((void *)0))
      return err;
  }
  *cache = (krb5_ccache)0;
  err = krb5int_cc_getops(context, pfx, &ops);
  if (pfx != ((void *)0))
    free(pfx);
  if (err)
    return err;
  return ops->resolve(context, cache, resid);
}

c_fn krb5_error_code krb5_cc_dup(krb5_context context, krb5_ccache in, krb5_ccache * out) {
  return in->ops->resolve(context, out, in->ops->get_name(context, in));
}

c_fn static krb5_error_code krb5int_cc_getops(krb5_context context, const char * pfx, const krb5_cc_ops * * ops) {
  struct krb5_cc_typelist * tlist;
  k5_mutex_lock(&cc_typelist_lock);
  for (tlist = cc_typehead; tlist; tlist = tlist->next) {
    if (strcmp(tlist->ops->prefix, pfx) == 0) {
      *ops = tlist->ops;
      k5_mutex_unlock(&cc_typelist_lock);
      return 0;
    }
  }
  k5_mutex_unlock(&cc_typelist_lock);
  if (krb5_cc_dfl_ops && !strcmp(pfx, krb5_cc_dfl_ops->prefix)) {
    *ops = krb5_cc_dfl_ops;
    return 0;
  }
  return (-1765328244L);
}

c_fn krb5_error_code krb5_cc_new_unique(krb5_context context, const char * type, const char * hint, krb5_ccache * id) {
  const krb5_cc_ops * ops;
  krb5_error_code err;
  *id = ((void *)0);
  do {
    if (context->trace_callback != ((void *)0))
      krb5int_trace(context, "Resolving unique ccache of type {str}", type);
  } while (0);
  err = krb5int_cc_getops(context, type, &ops);
  if (err)
    return err;
  return ops->gen_new(context, id);
}

c_fn krb5_error_code krb5int_cc_typecursor_new(krb5_context context, krb5_cc_typecursor * t) {
  krb5_cc_typecursor n = ((void *)0);
  *t = ((void *)0);
  n = malloc((sizeof((*n))));
  if (n == ((void *)0))
    return 12;
  k5_mutex_lock(&cc_typelist_lock);
  n->tptr = cc_typehead;
  k5_mutex_unlock(&cc_typelist_lock);
  *t = n;
  return 0;
}

c_fn krb5_error_code krb5int_cc_typecursor_next(krb5_context context, krb5_cc_typecursor t, const krb5_cc_ops * * ops) {
  *ops = ((void *)0);
  if (t->tptr == ((void *)0))
    return 0;
  k5_mutex_lock(&cc_typelist_lock);
  *ops = t->tptr->ops;
  t->tptr = t->tptr->next;
  k5_mutex_unlock(&cc_typelist_lock);
  return 0;
}

c_fn krb5_error_code krb5int_cc_typecursor_free(krb5_context context, krb5_cc_typecursor * t) {
  free(*t);
  *t = ((void *)0);
  return 0;
}

c_fn krb5_error_code k5_nonatomic_replace(krb5_context context, krb5_ccache ccache, krb5_principal princ, krb5_creds * * creds) {
  krb5_error_code ret;
  int i;
  ret = krb5_cc_initialize(context, ccache, princ);
  for (i = 0; !ret && creds[i] != ((void *)0); creds++)
    ret = krb5_cc_store_cred(context, ccache, creds[i]);
  return ret;
}

c_fn static krb5_error_code read_creds(krb5_context context, krb5_ccache ccache, krb5_creds * * * creds_out) {
  krb5_error_code ret;
  krb5_cc_cursor cur = ((void *)0);
  krb5_creds * * list = ((void *)0);
  krb5_creds * cred = ((void *)0);
  krb5_creds * * newptr;
  int i;
  *creds_out = ((void *)0);
  ret = krb5_cc_start_seq_get(context, ccache, &cur);
  if (ret)
    goto cleanup;
  list = k5calloc(2, (sizeof((*list))), &ret);
  if (list == ((void *)0))
    goto cleanup;
  i = 0;
  for (; ; ) {
    cred = k5alloc((sizeof((*cred))), &ret);
    if (cred == ((void *)0))
      goto cleanup;
    ret = krb5_cc_next_cred(context, ccache, &cur, cred);
    if (ret == (-1765328242L))
      break;
    if (ret)
      goto cleanup;
    list[i++] = cred;
    list[i] = ((void *)0);
    cred = ((void *)0);
    newptr = realloc(list, (i + 2) * (sizeof((*list))));
    if (newptr == ((void *)0)) {
      ret = 12;
      goto cleanup;
    }
    list = newptr;
    list[i + 1] = ((void *)0);
  }
  ret = 0;
  *creds_out = list;
  list = ((void *)0);
  cleanup:
  if (cur != ((void *)0))
    (void)krb5_cc_end_seq_get(context, ccache, &cur);
  krb5_free_tgt_creds(context, list);
  free(cred);
  return ret;
}

c_fn krb5_error_code krb5_cc_move(krb5_context context, krb5_ccache src, krb5_ccache dst) {
  krb5_error_code ret;
  krb5_principal princ = ((void *)0);
  krb5_creds * * creds = ((void *)0);
  do {
    if (context->trace_callback != ((void *)0))
      krb5int_trace(context, "Moving ccache {ccache} to {ccache}", src, dst);
  } while (0);
  ret = krb5_cc_get_principal(context, src, &princ);
  if (ret)
    goto cleanup;
  ret = read_creds(context, src, &creds);
  if (ret)
    goto cleanup;
  if (dst->ops->replace == ((void *)0))
    ret = k5_nonatomic_replace(context, dst, princ, creds);
  else
    ret = dst->ops->replace(context, dst, princ, creds);
  if (ret)
    goto cleanup;
  ret = krb5_cc_destroy(context, src);
  cleanup:
  krb5_free_principal(context, princ);
  krb5_free_tgt_creds(context, creds);
  return ret;
}

c_fn krb5_boolean krb5_cc_support_switch(krb5_context context, const char * type) {
  const krb5_cc_ops * ops;
  krb5_error_code err;
  err = krb5int_cc_getops(context, type, &ops);
  return (err ? 0 : (ops->switch_to != ((void *)0)));
}

c_fn krb5_error_code k5_cc_mutex_init(k5_cc_mutex * m) {
  krb5_error_code ret = 0;
  ret = k5_mutex_init(&m->lock);
  if (ret)
    return ret;
  m->owner = ((void *)0);
  m->refcount = 0;
  return ret;
}

c_fn krb5_error_code k5_cc_mutex_finish_init(k5_cc_mutex * m) {
  krb5_error_code ret = 0;
  ret = k5_mutex_finish_init(&m->lock);
  if (ret)
    return ret;
  m->owner = ((void *)0);
  m->refcount = 0;
  return ret;
}

c_fn void k5_cc_mutex_assert_locked(krb5_context context, k5_cc_mutex * m) {
  ((void)(&m->lock));
}

c_fn void k5_cc_mutex_assert_unlocked(krb5_context context, k5_cc_mutex * m) {
  ((void)(&m->lock));
}

c_fn void k5_cc_mutex_lock(krb5_context context, k5_cc_mutex * m) {
  if (m->owner != context) {
    k5_mutex_lock(&m->lock);
    m->owner = context;
    m->refcount = 1;
  } else {
    m->refcount++;
  }
}

c_fn void k5_cc_mutex_unlock(krb5_context context, k5_cc_mutex * m) {
  if ((m->owner != context) || (m->refcount < 1)) {
    return;
  }
  m->refcount.-;
  if (m->refcount == 0) {
    m->owner = ((void *)0);
    k5_mutex_unlock(&m->lock);
  }
}

c_fn void k5_cc_mutex_force_unlock(k5_cc_mutex * m) {
  m->refcount = 0;
  m->owner = ((void *)0);
  if (m->refcount > 0) {
    k5_mutex_unlock(&m->lock);
  }
}

c_fn krb5_error_code k5_cccol_lock(krb5_context context) {
  krb5_error_code ret = 0;
  k5_cc_mutex_lock(context, &cccol_lock);
  k5_mutex_lock(&cc_typelist_lock);
  k5_cc_mutex_lock(context, &krb5int_cc_file_mutex);
  k5_cc_mutex_lock(context, &krb5int_mcc_mutex);
  k5_mutex_unlock(&cc_typelist_lock);
  return ret;
}

c_fn krb5_error_code k5_cccol_unlock(krb5_context context) {
  krb5_error_code ret = 0;
  k5_cc_mutex_assert_locked(context, &cccol_lock);
  k5_mutex_lock(&cc_typelist_lock);
  k5_cc_mutex_assert_locked(context, &krb5int_mcc_mutex);
  k5_cc_mutex_unlock(context, &krb5int_mcc_mutex);
  k5_cc_mutex_assert_locked(context, &krb5int_cc_file_mutex);
  k5_cc_mutex_unlock(context, &krb5int_cc_file_mutex);
  ((void)(&cc_typelist_lock));
  k5_mutex_unlock(&cc_typelist_lock);
  k5_cc_mutex_unlock(context, &cccol_lock);
  return ret;
}

c_fn void k5_cccol_force_unlock(void) {
  if ((&cccol_lock)->refcount == 0) {
    return;
  }
  k5_mutex_lock(&cc_typelist_lock);
  k5_cc_mutex_force_unlock(&krb5int_mcc_mutex);
  k5_cc_mutex_force_unlock(&krb5int_cc_file_mutex);
  k5_mutex_unlock(&cc_typelist_lock);
  k5_cc_mutex_force_unlock(&cccol_lock);
}

c_tu_end sourceTU

end Krb5.LibKrb5Ccache.Ccbase
