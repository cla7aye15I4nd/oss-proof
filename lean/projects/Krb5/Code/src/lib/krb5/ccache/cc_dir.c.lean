import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibKrb5Ccache.CcDir

open C99

c_tu_begin sourceTU "src/lib/krb5/ccache/cc_dir.c"


c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef unsigned long __dev_t;

c_typedef unsigned int __uid_t;

c_typedef unsigned int __gid_t;

c_typedef unsigned long __ino_t;

c_typedef unsigned int __mode_t;

c_typedef unsigned long __nlink_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_typedef long __time_t;

c_typedef long __blksize_t;

c_typedef long __blkcnt_t;

c_typedef long __ssize_t;

c_typedef long __syscall_slong_t;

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

c_struct timespec {
  __time_t tv_sec;
  __syscall_slong_t tv_nsec;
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

c_pp "extern int strncmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncmp(const char * __s1, const char * __s2, size_t __n);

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

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_pp "extern void abort(void) __attribute__((nothrow, cold, noreturn));"
c_proto extern void abort(void);

c_pp "extern int mkstemp(char *) __attribute__((nonnull(1)));"
c_proto extern int mkstemp(char * __template);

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

c_pp "extern int rename(const char *, const char *) __attribute__((nothrow));"
c_proto extern int rename(const char * __old, const char * __new);

c_pp "extern int fclose(FILE *) __attribute__((nonnull(1)));"
c_proto extern int fclose(FILE * __stream);

c_pp "extern FILE * fopen(const char *restrict, const char *restrict) __attribute__((malloc));"
c_proto extern FILE * fopen(const char * __filename, const char * __modes);

c_pp "extern FILE * fdopen(int, const char *) __attribute__((nothrow, malloc));"
c_proto extern FILE * fdopen(int __fd, const char * __modes);

c_pp "extern int fprintf(FILE *restrict, const char *restrict, ...) __attribute__((nonnull(1)));"
c_proto extern int fprintf(FILE * __stream, const char * __format, ...);

c_pp "extern int asprintf(char **restrict, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int asprintf(char * * __ptr, const char * __fmt, ...);

c_pp "extern char * fgets(char *restrict, int, FILE *restrict) __attribute__((nonnull(3)));"
c_proto extern char * fgets(char * __s, int __n, FILE * __stream);

c_struct iovec {
  void * iov_base;
  size_t iov_len;
};

c_struct stat {
  __dev_t st_dev;
  __ino_t st_ino;
  __nlink_t st_nlink;
  __mode_t st_mode;
  __uid_t st_uid;
  __gid_t st_gid;
  int __pad0;
  __dev_t st_rdev;
  __off_t st_size;
  __blksize_t st_blksize;
  __blkcnt_t st_blocks;
  struct timespec st_atim;
  struct timespec st_mtim;
  struct timespec st_ctim;
  __syscall_slong_t __glibc_reserved[3];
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

c_proto long k5_path_split(const char * path, char * * parent_out, char * * basename_out);

c_proto long k5_path_join(const char * path1, const char * path2, char * * path_out);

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

c_typedef krb5_int32 krb5_prompt_type;

c_proto void krb5_set_error_message(krb5_context ctx, krb5_error_code code, const char * fmt, ...);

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

c_pp "extern int stat(const char *restrict, struct stat *restrict) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern int stat(const char * __file, struct stat * __buf);

c_pp "extern int chmod(const char *, __mode_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern int chmod(const char * __file, __mode_t __mode);

c_pp "extern int mkdir(const char *, __mode_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern int mkdir(const char * __path, __mode_t __mode);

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

c_struct _krb5_ccache {
  krb5_magic magic;
  const struct _krb5_cc_ops * ops;
  krb5_pointer data;
};

c_proto krb5_error_code krb5int_fcc_new_unique(krb5_context context, char * template, krb5_ccache * id);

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

c_struct dirent {
  __ino_t d_ino;
  __off_t d_off;
  unsigned short d_reclen;
  unsigned char d_type;
  char d_name[256];
};

c_fwd struct __dirstream;

c_typedef struct __dirstream DIR;

c_pp "extern int closedir(DIR *) __attribute__((nonnull(1)));"
c_proto extern int closedir(DIR * __dirp);

c_pp "extern DIR * opendir(const char *) __attribute__((nonnull(1), malloc));"
c_proto extern DIR * opendir(const char * __name);

c_pp "extern struct dirent * readdir(DIR *) __attribute__((nonnull(1)));"
c_proto extern struct dirent * readdir(DIR * __dirp);

c_global extern const krb5_cc_ops krb5_dcc_ops;

c_global extern const krb5_cc_ops krb5_fcc_ops;

c_struct dcc_data_st {
  char * residual;
  krb5_ccache fcc;
};

c_typedef struct dcc_data_st dcc_data;

c_fn static inline krb5_boolean filename_is_cache(const char * filename) {
  return (strncmp(filename, "tkt", 3) == 0);
}

c_fn static inline krb5_error_code primary_pathname(const char * dirname, char * * path_out) {
  return k5_path_join(dirname, "primary", path_out);
}

c_fn static krb5_error_code subsidiary_residual(const char * dirname, const char * filename, char * * out) {
  krb5_error_code ret;
  char * path;
  char * residual;
  *out = ((void *)0);
  ret = k5_path_join(dirname, filename, &path);
  if (ret)
    return ret;
  ret = asprintf(&residual, ":%s", path);
  free(path);
  if (ret < 0)
    return 12;
  *out = residual;
  return 0;
}

c_fn static inline krb5_error_code split_path(krb5_context context, const char * path, char * * dirname_out, char * * filename_out) {
  krb5_error_code ret;
  char * dirname;
  char * filename;
  *dirname_out = ((void *)0);
  *filename_out = ((void *)0);
  ret = k5_path_split(path, &dirname, &filename);
  if (ret)
    return ret;
  if (*dirname == '\x00') {
    ret = (-1765328245L);
    krb5_set_error_message(context, ret, dcgettext("mit-krb5", "Subsidiary cache path %s has no parent directory", 5), path);
    goto error;
  }
  if (!filename_is_cache(filename)) {
    ret = (-1765328245L);
    krb5_set_error_message(context, ret, dcgettext("mit-krb5", "Subsidiary cache path %s filename does not begin with \"tkt\"", 5), path);
    goto error;
  }
  *dirname_out = dirname;
  *filename_out = filename;
  return 0;
  error:
  free(dirname);
  free(filename);
  return ret;
}

c_fn static krb5_error_code read_primary_file(krb5_context context, const char * primary_path, const char * dirname, char * * residual_out) {
  FILE * fp;
  char buf[64];
  char * ret;
  size_t len;
  *residual_out = ((void *)0);
  fp = fopen(primary_path, "r");
  if (fp == ((void *)0))
    return 2;
  ret = fgets(buf, (sizeof((buf))), fp);
  fclose(fp);
  if (ret == ((void *)0))
    return (-1765328191L);
  len = strlen(buf);
  if (len == 0 || buf[len - 1] != '\x0a' || !filename_is_cache(buf) || strchr(buf, '/') || strchr(buf, '\x5c')) {
    krb5_set_error_message(context, (-1765328185L), dcgettext("mit-krb5", "%s contains invalid filename", 5), primary_path);
    return (-1765328185L);
  }
  buf[len - 1] = '\x00';
  return subsidiary_residual(dirname, buf, residual_out);
}

c_fn static krb5_error_code write_primary_file(const char * primary_path, const char * contents) {
  krb5_error_code ret = (-1765328191L);
  char * newpath = ((void *)0);
  FILE * fp = ((void *)0);
  int fd = -1;
  int status;
  if (asprintf(&newpath, "%s.XXXXXX", primary_path) < 0)
    return 12;
  fd = mkstemp(newpath);
  if (fd < 0)
    goto cleanup;
  chmod(newpath, 256 | 128);
  fp = fdopen(fd, "w");
  if (fp == ((void *)0))
    goto cleanup;
  fd = -1;
  if (fprintf(fp, "%s\x0a", contents) < 0)
    goto cleanup;
  status = fclose(fp);
  fp = ((void *)0);
  if (status == (-1))
    goto cleanup;
  fp = ((void *)0);
  if (rename(newpath, primary_path) != 0)
    goto cleanup;
  ret = 0;
  cleanup:
  if (fd >= 0)
    close(fd);
  if (fp != ((void *)0))
    fclose(fp);
  free(newpath);
  return ret;
}

c_fn static krb5_error_code verify_dir(krb5_context context, const char * dirname) {
  struct stat st;
  if (stat(dirname, &st) < 0) {
    if ((*__errno_location()) == 2 && mkdir(dirname, (256 | 128 | 64)) == 0)
      return 0;
    krb5_set_error_message(context, (-1765328189L), dcgettext("mit-krb5", "Credential cache directory %s does not exist", 5), dirname);
    return (-1765328189L);
  }
  if (!((((st.st_mode)) & 61440) == (16384))) {
    krb5_set_error_message(context, (-1765328185L), dcgettext("mit-krb5", "Credential cache directory %s exists but is not a directory", 5), dirname);
    return (-1765328185L);
  }
  return 0;
}

c_fn static krb5_error_code get_context_default_dir(krb5_context context, char * * dirname_out) {
  const char * defname;
  char * dirname;
  *dirname_out = ((void *)0);
  defname = krb5_cc_default_name(context);
  if (defname == ((void *)0))
    return 0;
  if (strncmp(defname, "DIR:", 4) != 0 || defname[4] == ':' || defname[4] == '\x00')
    return 0;
  dirname = strdup(defname + 4);
  if (dirname == ((void *)0))
    return 12;
  *dirname_out = dirname;
  return 0;
}

c_fn static krb5_error_code get_context_subsidiary_file(krb5_context context, char * * subsidiary_out) {
  const char * defname;
  char * residual;
  *subsidiary_out = ((void *)0);
  defname = krb5_cc_default_name(context);
  if (defname == ((void *)0) || strncmp(defname, "DIR::", 5) != 0)
    return 0;
  residual = strdup(defname + 4);
  if (residual == ((void *)0))
    return 12;
  *subsidiary_out = residual;
  return 0;
}

c_fn static const char * dcc_get_name(krb5_context context, krb5_ccache cache) {
  dcc_data * data = cache->data;
  return data->residual;
}

c_fn static krb5_error_code make_cache(const char * residual, krb5_ccache fcc, krb5_ccache * cache_out) {
  krb5_ccache cache = ((void *)0);
  dcc_data * data = ((void *)0);
  char * residual_copy = ((void *)0);
  cache = malloc((sizeof((*cache))));
  if (cache == ((void *)0))
    goto oom;
  data = malloc((sizeof((*data))));
  if (data == ((void *)0))
    goto oom;
  residual_copy = strdup(residual);
  if (residual_copy == ((void *)0))
    goto oom;
  data->residual = residual_copy;
  data->fcc = fcc;
  cache->ops = &krb5_dcc_ops;
  cache->data = data;
  cache->magic = (-1760647380L);
  *cache_out = cache;
  return 0;
  oom:
  free(cache);
  free(data);
  free(residual_copy);
  return 12;
}

c_fn static krb5_error_code dcc_resolve(krb5_context context, krb5_ccache * cache_out, const char * residual) {
  krb5_error_code ret;
  krb5_ccache fcc;
  char * primary_path = ((void *)0);
  char * sresidual = ((void *)0);
  char * dirname;
  char * filename;
  *cache_out = ((void *)0);
  if (*residual == ':') {
    ret = split_path(context, residual + 1, &dirname, &filename);
    if (ret)
      return ret;
    ret = verify_dir(context, dirname);
    free(dirname);
    free(filename);
    if (ret)
      return ret;
  } else {
    ret = verify_dir(context, residual);
    if (ret)
      return ret;
    ret = primary_pathname(residual, &primary_path);
    if (ret)
      goto cleanup;
    ret = read_primary_file(context, primary_path, residual, &sresidual);
    if (ret == 2) {
      ret = write_primary_file(primary_path, "tkt");
      if (ret)
        goto cleanup;
      ret = subsidiary_residual(residual, "tkt", &sresidual);
    }
    if (ret)
      goto cleanup;
    residual = sresidual;
  }
  ret = krb5_fcc_ops.resolve(context, &fcc, residual + 1);
  if (ret)
    goto cleanup;
  ret = make_cache(residual, fcc, cache_out);
  if (ret)
    krb5_fcc_ops.close(context, fcc);
  cleanup:
  free(primary_path);
  free(sresidual);
  return ret;
}

c_fn static krb5_error_code dcc_gen_new(krb5_context context, krb5_ccache * cache_out) {
  krb5_error_code ret;
  char * dirname = ((void *)0);
  char * template = ((void *)0);
  char * residual = ((void *)0);
  krb5_ccache fcc = ((void *)0);
  *cache_out = ((void *)0);
  ret = get_context_default_dir(context, &dirname);
  if (ret)
    return ret;
  if (dirname == ((void *)0)) {
    krb5_set_error_message(context, (-1750600188L), dcgettext("mit-krb5", "Can't create new subsidiary cache because default cache is not a directory collection", 5));
    return (-1750600188L);
  }
  ret = verify_dir(context, dirname);
  if (ret)
    goto cleanup;
  ret = k5_path_join(dirname, "tktXXXXXX", &template);
  if (ret)
    goto cleanup;
  ret = krb5int_fcc_new_unique(context, template, &fcc);
  if (ret)
    goto cleanup;
  if (asprintf(&residual, ":%s", template) < 0) {
    ret = 12;
    goto cleanup;
  }
  ret = make_cache(residual, fcc, cache_out);
  if (ret)
    goto cleanup;
  fcc = ((void *)0);
  cleanup:
  if (fcc != ((void *)0))
    krb5_fcc_ops.destroy(context, fcc);
  free(dirname);
  free(template);
  free(residual);
  return ret;
}

c_fn static krb5_error_code dcc_init(krb5_context context, krb5_ccache cache, krb5_principal princ) {
  dcc_data * data = cache->data;
  return krb5_fcc_ops.init(context, data->fcc, princ);
}

c_fn static krb5_error_code dcc_destroy(krb5_context context, krb5_ccache cache) {
  dcc_data * data = cache->data;
  krb5_error_code ret;
  ret = krb5_fcc_ops.destroy(context, data->fcc);
  free(data->residual);
  free(data);
  free(cache);
  return ret;
}

c_fn static krb5_error_code dcc_close(krb5_context context, krb5_ccache cache) {
  dcc_data * data = cache->data;
  krb5_error_code ret;
  ret = krb5_fcc_ops.close(context, data->fcc);
  free(data->residual);
  free(data);
  free(cache);
  return ret;
}

c_fn static krb5_error_code dcc_store(krb5_context context, krb5_ccache cache, krb5_creds * creds) {
  dcc_data * data = cache->data;
  return krb5_fcc_ops.store(context, data->fcc, creds);
}

c_fn static krb5_error_code dcc_retrieve(krb5_context context, krb5_ccache cache, krb5_flags flags, krb5_creds * mcreds, krb5_creds * creds) {
  dcc_data * data = cache->data;
  return krb5_fcc_ops.retrieve(context, data->fcc, flags, mcreds, creds);
}

c_fn static krb5_error_code dcc_get_princ(krb5_context context, krb5_ccache cache, krb5_principal * princ_out) {
  dcc_data * data = cache->data;
  return krb5_fcc_ops.get_princ(context, data->fcc, princ_out);
}

c_fn static krb5_error_code dcc_get_first(krb5_context context, krb5_ccache cache, krb5_cc_cursor * cursor) {
  dcc_data * data = cache->data;
  return krb5_fcc_ops.get_first(context, data->fcc, cursor);
}

c_fn static krb5_error_code dcc_get_next(krb5_context context, krb5_ccache cache, krb5_cc_cursor * cursor, krb5_creds * creds) {
  dcc_data * data = cache->data;
  return krb5_fcc_ops.get_next(context, data->fcc, cursor, creds);
}

c_fn static krb5_error_code dcc_end_get(krb5_context context, krb5_ccache cache, krb5_cc_cursor * cursor) {
  dcc_data * data = cache->data;
  return krb5_fcc_ops.end_get(context, data->fcc, cursor);
}

c_fn static krb5_error_code dcc_remove_cred(krb5_context context, krb5_ccache cache, krb5_flags flags, krb5_creds * creds) {
  dcc_data * data = cache->data;
  return krb5_fcc_ops.remove_cred(context, data->fcc, flags, creds);
}

c_fn static krb5_error_code dcc_set_flags(krb5_context context, krb5_ccache cache, krb5_flags flags) {
  dcc_data * data = cache->data;
  return krb5_fcc_ops.set_flags(context, data->fcc, flags);
}

c_fn static krb5_error_code dcc_get_flags(krb5_context context, krb5_ccache cache, krb5_flags * flags_out) {
  dcc_data * data = cache->data;
  return krb5_fcc_ops.get_flags(context, data->fcc, flags_out);
}

c_struct dcc_ptcursor_data {
  char * primary;
  char * dirname;
  DIR * dir;
  krb5_boolean first;
};

c_fn static krb5_error_code make_cursor(char * dirname, char * primary, DIR * dir, krb5_cc_ptcursor * cursor_out) {
  krb5_cc_ptcursor cursor;
  struct dcc_ptcursor_data * data;
  *cursor_out = ((void *)0);
  data = malloc((sizeof((*data))));
  if (data == ((void *)0))
    return 12;
  cursor = malloc((sizeof((*cursor))));
  if (cursor == ((void *)0)) {
    free(data);
    return 12;
  }
  data->dirname = dirname;
  data->primary = primary;
  data->dir = dir;
  data->first = 1;
  cursor->ops = &krb5_dcc_ops;
  cursor->data = data;
  *cursor_out = cursor;
  return 0;
}

c_fn static krb5_error_code dcc_ptcursor_new(krb5_context context, krb5_cc_ptcursor * cursor_out) {
  krb5_error_code ret;
  char * dirname = ((void *)0);
  char * primary_path = ((void *)0);
  char * primary = ((void *)0);
  DIR * dir = ((void *)0);
  *cursor_out = ((void *)0);
  ret = get_context_subsidiary_file(context, &primary);
  if (ret)
    goto cleanup;
  if (primary != ((void *)0)) {
    ret = make_cursor(((void *)0), primary, ((void *)0), cursor_out);
    if (ret)
      free(primary);
    return ret;
  }
  ret = get_context_default_dir(context, &dirname);
  if (ret || dirname == ((void *)0))
    goto cleanup;
  dir = opendir(dirname);
  if (dir == ((void *)0))
    goto cleanup;
  ret = primary_pathname(dirname, &primary_path);
  if (ret)
    goto cleanup;
  ret = read_primary_file(context, primary_path, dirname, &primary);
  if (ret)
    krb5_clear_error_message(context);
  ret = make_cursor(dirname, primary, dir, cursor_out);
  if (ret)
    goto cleanup;
  dirname = primary = ((void *)0);
  dir = ((void *)0);
  cleanup:
  free(dirname);
  free(primary_path);
  free(primary);
  if (dir)
    closedir(dir);
  if (*cursor_out == ((void *)0))
    return make_cursor(((void *)0), ((void *)0), ((void *)0), cursor_out);
  return 0;
}

c_fn static krb5_error_code dcc_ptcursor_next(krb5_context context, krb5_cc_ptcursor cursor, krb5_ccache * cache_out) {
  struct dcc_ptcursor_data * data = cursor->data;
  struct dirent * ent;
  char * residual;
  krb5_error_code ret;
  struct stat sb;
  *cache_out = ((void *)0);
  if (data->first) {
    data->first = 0;
    if (data->primary != ((void *)0) && stat(data->primary + 1, &sb) == 0)
      return dcc_resolve(context, cache_out, data->primary);
  }
  if (data->dir == ((void *)0))
    return 0;
  while ((ent = readdir(data->dir)) != ((void *)0)) {
    if (!filename_is_cache(ent->d_name))
      continue;
    ret = subsidiary_residual(data->dirname, ent->d_name, &residual);
    if (ret)
      return ret;
    if (data->primary != ((void *)0) && strcmp(residual, data->primary) == 0) {
      free(residual);
      continue;
    }
    ret = dcc_resolve(context, cache_out, residual);
    free(residual);
    return ret;
  }
  closedir(data->dir);
  data->dir = ((void *)0);
  return 0;
}

c_fn static krb5_error_code dcc_ptcursor_free(krb5_context context, krb5_cc_ptcursor * cursor) {
  struct dcc_ptcursor_data * data = (*cursor)->data;
  if (data->dir)
    closedir(data->dir);
  free(data->dirname);
  free(data->primary);
  free(data);
  free(*cursor);
  *cursor = ((void *)0);
  return 0;
}

c_fn static krb5_error_code dcc_replace(krb5_context context, krb5_ccache cache, krb5_principal princ, krb5_creds * * creds) {
  dcc_data * data = cache->data;
  return krb5_fcc_ops.replace(context, data->fcc, princ, creds);
}

c_fn static krb5_error_code dcc_lock(krb5_context context, krb5_ccache cache) {
  dcc_data * data = cache->data;
  return krb5_fcc_ops.lock(context, data->fcc);
}

c_fn static krb5_error_code dcc_unlock(krb5_context context, krb5_ccache cache) {
  dcc_data * data = cache->data;
  return krb5_fcc_ops.unlock(context, data->fcc);
}

c_fn static krb5_error_code dcc_switch_to(krb5_context context, krb5_ccache cache) {
  dcc_data * data = cache->data;
  char * primary_path = ((void *)0);
  char * dirname = ((void *)0);
  char * filename = ((void *)0);
  krb5_error_code ret;
  ret = split_path(context, data->residual + 1, &dirname, &filename);
  if (ret)
    return ret;
  ret = primary_pathname(dirname, &primary_path);
  if (ret)
    goto cleanup;
  ret = write_primary_file(primary_path, filename);
  cleanup:
  free(primary_path);
  free(dirname);
  free(filename);
  return ret;
}

c_global const krb5_cc_ops krb5_dcc_ops = {
  0, "DIR", dcc_get_name, dcc_resolve, dcc_gen_new, dcc_init, dcc_destroy, dcc_close,
  dcc_store, dcc_retrieve, dcc_get_princ, dcc_get_first, dcc_get_next, dcc_end_get, dcc_remove_cred, dcc_set_flags,
  dcc_get_flags, dcc_ptcursor_new, dcc_ptcursor_next, dcc_ptcursor_free, dcc_replace, ((void *)0), dcc_lock, dcc_unlock,
  dcc_switch_to
};

c_tu_end sourceTU

end Krb5.LibKrb5Ccache.CcDir
