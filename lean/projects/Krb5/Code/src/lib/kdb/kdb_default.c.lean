import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibKdb.KdbDefault

open C99

c_tu_begin sourceTU "src/lib/kdb/kdb_default.c"


c_typedef unsigned char __uint8_t;

c_typedef short __int16_t;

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

c_pp "extern char * strncpy(char *restrict, const char *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern char * strncpy(char * __dest, const char * __src, size_t __n);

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

c_pp "extern int rename(const char *, const char *) __attribute__((nothrow));"
c_proto extern int rename(const char * __old, const char * __new);

c_pp "extern int fclose(FILE *) __attribute__((nonnull(1)));"
c_proto extern int fclose(FILE * __stream);

c_pp "extern FILE * fopen(const char *restrict, const char *restrict) __attribute__((malloc));"
c_proto extern FILE * fopen(const char * __filename, const char * __modes);

c_pp "extern int fprintf(FILE *restrict, const char *restrict, ...) __attribute__((nonnull(1)));"
c_proto extern int fprintf(FILE * __stream, const char * __format, ...);

c_pp "extern int snprintf(char *restrict, size_t, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int snprintf(char * __s, size_t __maxlen, const char * __format, ...);

c_pp "extern int asprintf(char **restrict, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int asprintf(char * * __ptr, const char * __fmt, ...);

c_pp "extern unsigned long fread(void *restrict, size_t, size_t, FILE *restrict) __attribute__((nonnull(4)));"
c_proto extern unsigned long fread(void * __ptr, size_t __size, size_t __n, FILE * __stream);

c_pp "extern int fileno(FILE *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int fileno(FILE * __stream);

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

c_proto extern int fcntl(int __fd, int __cmd, ...);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_typedef __socklen_t socklen_t;

c_pp "extern int unlink(const char *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int unlink(const char * __name);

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

c_pp "extern char * dcgettext(const char *, const char *, int) __attribute__((nothrow));"
c_proto extern char * dcgettext(const char * __domainname, const char * __msgid, int __category);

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

c_typedef krb5_pointer krb5_kt_cursor;

c_struct krb5_keytab_entry_st {
  krb5_magic magic;
  krb5_principal principal;
  krb5_timestamp timestamp;
  krb5_kvno vno;
  krb5_keyblock key;
};

c_typedef struct krb5_keytab_entry_st krb5_keytab_entry;

c_fwd struct _krb5_kt;

c_typedef struct _krb5_kt * krb5_keytab;

c_proto krb5_error_code krb5_kt_close(krb5_context context, krb5_keytab keytab);

c_proto krb5_error_code krb5_kt_get_entry(krb5_context context, krb5_keytab keytab, krb5_const_principal principal, krb5_kvno vno, krb5_enctype enctype, krb5_keytab_entry * entry);

c_proto krb5_error_code krb5_kt_resolve(krb5_context context, const char * name, krb5_keytab * ktid);

c_proto krb5_error_code krb5_kt_free_entry(krb5_context context, krb5_keytab_entry * entry);

c_proto krb5_error_code krb5_kt_add_entry(krb5_context context, krb5_keytab id, krb5_keytab_entry * entry);

c_typedef krb5_int32 krb5_prompt_type;

c_proto void krb5_set_error_message(krb5_context ctx, krb5_error_code code, const char * fmt, ...);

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

c_struct _krb5_kt_ops {
  krb5_magic magic;
  char * prefix;
  krb5_error_code (*resolve)(krb5_context, const char *, krb5_keytab *);
  krb5_error_code (*get_name)(krb5_context, krb5_keytab, char *, unsigned int);
  krb5_error_code (*close)(krb5_context, krb5_keytab);
  krb5_error_code (*get)(krb5_context, krb5_keytab, krb5_const_principal, krb5_kvno, krb5_enctype, krb5_keytab_entry *);
  krb5_error_code (*start_seq_get)(krb5_context, krb5_keytab, krb5_kt_cursor *);
  krb5_error_code (*get_next)(krb5_context, krb5_keytab, krb5_keytab_entry *, krb5_kt_cursor *);
  krb5_error_code (*end_get)(krb5_context, krb5_keytab, krb5_kt_cursor *);
  krb5_error_code (*add)(krb5_context, krb5_keytab, krb5_keytab_entry *);
  krb5_error_code (*remove)(krb5_context, krb5_keytab, krb5_keytab_entry *);
};

c_struct _krb5_kt {
  krb5_magic magic;
  const struct _krb5_kt_ops * ops;
  krb5_pointer data;
};

c_proto krb5_boolean krb5_is_permitted_enctype(krb5_context arg0, krb5_enctype arg1);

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

c_struct _krb5_tl_data {
  struct _krb5_tl_data * tl_data_next;
  krb5_int16 tl_data_type;
  krb5_ui_2 tl_data_length;
  krb5_octet * tl_data_contents;
};

c_typedef struct _krb5_tl_data krb5_tl_data;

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

c_struct _krb5_mkey_aux_node {
  struct _krb5_mkey_aux_node * next;
  krb5_kvno mkey_kvno;
  krb5_key_data latest_mkey;
};

c_typedef struct _krb5_mkey_aux_node krb5_mkey_aux_node;

c_struct _krb5_keylist_node {
  krb5_keyblock keyblock;
  krb5_kvno kvno;
  struct _krb5_keylist_node * next;
};

c_typedef struct _krb5_keylist_node krb5_keylist_node;

c_proto krb5_error_code krb5_db_get_principal(krb5_context kcontext, krb5_const_principal search_for, unsigned int flags, krb5_db_entry * * entry);

c_proto void krb5_db_free_principal(krb5_context kcontext, krb5_db_entry * entry);

c_proto krb5_error_code krb5_db_put_principal(krb5_context kcontext, krb5_db_entry * entry);

c_proto krb5_error_code krb5_db_delete_principal(krb5_context kcontext, krb5_principal search_for);

c_proto krb5_error_code krb5_dbe_decrypt_key_data(krb5_context context, const krb5_keyblock * mkey, const krb5_key_data * key_data, krb5_keyblock * dbkey, krb5_keysalt * keysalt);

c_proto krb5_error_code krb5_dbe_lookup_mkey_aux(krb5_context context, krb5_db_entry * entry, krb5_mkey_aux_node * * mkey_aux_data_list);

c_proto krb5_error_code krb5_dbe_specialize_salt(krb5_context context, krb5_db_entry * entry);

c_proto krb5_error_code krb5_dbe_def_search_enctype(krb5_context kcontext, krb5_db_entry * dbentp, krb5_int32 * start, krb5_int32 ktype, krb5_int32 stype, krb5_int32 kvno, krb5_key_data * * kdatap);

c_proto krb5_error_code krb5_def_store_mkey_list(krb5_context context, char * keyfile, krb5_principal mname, krb5_keylist_node * keylist, char * master_pwd);

c_proto krb5_error_code krb5_db_def_fetch_mkey(krb5_context context, krb5_principal mname, krb5_keyblock * key, krb5_kvno * kvno, char * db_args);

c_proto krb5_error_code krb5_def_fetch_mkey_list(krb5_context context, krb5_principal mprinc, const krb5_keyblock * mkey, krb5_keylist_node * * mkeys_list);

c_proto krb5_error_code krb5_db_def_rename_principal(krb5_context kcontext, krb5_const_principal source, krb5_const_principal target);

c_proto void krb5_dbe_free_key_list(krb5_context arg0, krb5_keylist_node * arg1);

c_proto void krb5_dbe_free_mkey_aux_list(krb5_context arg0, krb5_mkey_aux_node * arg1);

c_fn krb5_error_code krb5_dbe_def_search_enctype(krb5_context context, krb5_db_entry * ent, krb5_int32 * start, krb5_int32 enctype, krb5_int32 salttype, krb5_int32 kvno, krb5_key_data * * kd_out) {
  krb5_key_data * kd;
  krb5_int32 db_salttype;
  krb5_boolean saw_non_permitted = 0;
  int i;
  *kd_out = ((void *)0);
  if (enctype != -1 && !krb5_is_permitted_enctype(context, enctype))
    return (-1780008418L);
  if (ent->n_key_data == 0)
    return (-1780008417L);
  if (kvno == 0)
    kvno = ent->key_data[0].key_data_kvno;
  for (i = *start; i < ent->n_key_data; i++) {
    kd = &ent->key_data[i];
    db_salttype = (kd->key_data_ver > 1) ? kd->key_data_type[1] : 0;
    if (enctype != -1 && kd->key_data_type[0] != enctype)
      continue;
    if (salttype >= 0 && db_salttype != salttype)
      continue;
    if (kvno >= 0 && kd->key_data_kvno < kvno)
      break;
    if (kvno >= 0 && kd->key_data_kvno != kvno)
      continue;
    if (!krb5_is_permitted_enctype(context, kd->key_data_type[0])) {
      saw_non_permitted = 1;
      continue;
    }
    *start = i + 1;
    *kd_out = kd;
    return 0;
  }
  return (*start == 0 && saw_non_permitted) ? (-1780008418L) : (-1780008417L);
}

c_fn krb5_error_code krb5_def_store_mkey_list(krb5_context context, char * keyfile, krb5_principal mname, krb5_keylist_node * keylist, char * master_pwd) {
  krb5_error_code retval = 0;
  char defkeyfile[4097];
  char * tmp_ktname = ((void *)0);
  char * tmp_ktpath;
  krb5_data * realm = (&(mname)->realm);
  krb5_keytab kt = ((void *)0);
  krb5_keytab_entry new_entry;
  struct stat stb;
  int statrc;
  if (!keyfile) {
    (void)snprintf(defkeyfile, (sizeof((defkeyfile))), "%s%s", "/usr/local/var/krb5kdc/.k5.", realm->data);
    keyfile = defkeyfile;
  }
  if ((statrc = stat(keyfile, &stb)) >= 0) {
    if (!((((stb.st_mode)) & 61440) == (32768))) {
      retval = 22;
      krb5_set_error_message(context, retval, dcgettext("mit-krb5", "keyfile (%s) is not a regular file: %s", 5), keyfile, error_message(retval));
      goto out;
    }
  }
  retval = asprintf(&tmp_ktname, "FILE:%s_tmp", keyfile);
  if (retval < 0) {
    krb5_set_error_message(context, retval, dcgettext("mit-krb5", "Could not create temp keytab file name.", 5));
    goto out;
  }
  tmp_ktpath = tmp_ktname + ((sizeof(("FILE:"))) - 1);
  statrc = stat(tmp_ktpath, &stb);
  if (statrc == -1 && (*__errno_location()) != 2) {
    retval = (*__errno_location());
    goto out;
  } else
    if (statrc == 0) {
      retval = 17;
      krb5_set_error_message(context, retval, dcgettext("mit-krb5", "Temporary stash file already exists: %s.", 5), tmp_ktpath);
      goto out;
    }
  retval = krb5_kt_resolve(context, tmp_ktname, &kt);
  if (retval != 0)
    goto out;
  while (keylist && !retval) {
    memset(&new_entry, 0, (sizeof((new_entry))));
    new_entry.principal = mname;
    new_entry.key = keylist->keyblock;
    new_entry.vno = keylist->kvno;
    retval = krb5_kt_add_entry(context, kt, &new_entry);
    keylist = keylist->next;
  }
  krb5_kt_close(context, kt);
  if (retval != 0) {
    (void)unlink(tmp_ktpath);
  } else {
    if (rename(tmp_ktpath, keyfile) < 0) {
      retval = (*__errno_location());
      krb5_set_error_message(context, retval, dcgettext("mit-krb5", "rename of temporary keyfile (%s) to (%s) failed: %s", 5), tmp_ktpath, keyfile, error_message((*__errno_location())));
    }
  }
  out:
  if (tmp_ktname != ((void *)0))
    free(tmp_ktname);
  return retval;
}

c_fn static krb5_error_code krb5_db_def_fetch_mkey_stash(krb5_context context, const char * keyfile, krb5_keyblock * key, krb5_kvno * kvno) {
  krb5_error_code retval = 0;
  krb5_ui_2 enctype;
  krb5_ui_4 keylength;
  FILE * kf = ((void *)0);
  if (!(kf = fopen(keyfile, "rb")))
    return (-1780008429L);
  ((void)fcntl((fileno(kf)), 2, 1));
  if (fread((krb5_pointer)&enctype, 2, 1, kf) != 1) {
    retval = (-1780008429L);
    goto errout;
  }
  if (key->enctype == 511)
    key->enctype = enctype;
  else
    if (enctype != key->enctype) {
      retval = (-1780008428L);
      goto errout;
    }
  if (fread((krb5_pointer)&keylength, (sizeof((keylength))), 1, kf) != 1) {
    retval = (-1780008429L);
    goto errout;
  }
  key->length = keylength;
  if (!key->length || key->length > 1024) {
    retval = (-1780008428L);
    goto errout;
  }
  if (!(key->contents = (krb5_octet *)malloc(key->length))) {
    retval = 12;
    goto errout;
  }
  if (fread((krb5_pointer)key->contents, (sizeof((key->contents[0]))), key->length, kf) != key->length) {
    retval = (-1780008429L);
    explicit_bzero(key->contents, key->length);
    free(key->contents);
    key->contents = 0;
  } else
    retval = 0;
  if (kvno && *kvno == 0)
    *kvno = 1;
  errout:
  (void)fclose(kf);
  return retval;
}

c_fn static krb5_error_code krb5_db_def_fetch_mkey_keytab(krb5_context context, const char * keyfile, krb5_principal mname, krb5_keyblock * key, krb5_kvno * kvno) {
  krb5_error_code retval = 0;
  krb5_keytab kt = ((void *)0);
  krb5_keytab_entry kt_ent;
  krb5_enctype enctype = 0;
  if ((retval = krb5_kt_resolve(context, keyfile, &kt)) != 0)
    goto errout;
  if (key->enctype != 511)
    enctype = key->enctype;
  if ((retval = krb5_kt_get_entry(context, kt, mname, kvno ? *kvno : 0, enctype, &kt_ent)) == 0) {
    if (key->enctype == 511)
      key->enctype = kt_ent.key.enctype;
    if (((int)kt_ent.key.length) < 0) {
      retval = (-1780008428L);
      krb5_kt_free_entry(context, &kt_ent);
      goto errout;
    }
    key->length = kt_ent.key.length;
    if (kvno != ((void *)0) && *kvno == 0)
      *kvno = kt_ent.vno;
    key->contents = k5memdup(kt_ent.key.contents, kt_ent.key.length, &retval);
    if (key->contents == ((void *)0)) {
      krb5_kt_free_entry(context, &kt_ent);
      goto errout;
    }
    krb5_kt_free_entry(context, &kt_ent);
  }
  errout:
  if (kt)
    krb5_kt_close(context, kt);
  return retval;
}

c_fn krb5_error_code krb5_db_def_fetch_mkey(krb5_context context, krb5_principal mname, krb5_keyblock * key, krb5_kvno * kvno, char * db_args) {
  krb5_error_code retval;
  char keyfile[4097];
  krb5_data * realm = (&(mname)->realm);
  key->magic = (-1760647421L);
  if (db_args != ((void *)0)) {
    (void)strncpy(keyfile, db_args, (sizeof((keyfile))));
  } else {
    (void)snprintf(keyfile, (sizeof((keyfile))), "%s%s", "/usr/local/var/krb5kdc/.k5.", realm->data);
  }
  keyfile[(sizeof((keyfile))) - 1] = '\x00';
  retval = krb5_db_def_fetch_mkey_keytab(context, keyfile, mname, key, kvno);
  if (retval == (-1765328171L))
    retval = krb5_db_def_fetch_mkey_stash(context, keyfile, key, kvno);
  if (retval != 0) {
    krb5_set_error_message(context, (-1780008429L), dcgettext("mit-krb5", "Can not fetch master key (error: %s).", 5), error_message(retval));
    return (-1780008429L);
  } else
    return 0;
}

c_fn krb5_error_code krb5_def_fetch_mkey_list(krb5_context context, krb5_principal mprinc, const krb5_keyblock * mkey, krb5_keylist_node * * mkeys_list) {
  krb5_error_code retval;
  krb5_db_entry * master_entry;
  krb5_boolean found_key = 0;
  krb5_keyblock cur_mkey;
  krb5_keylist_node * mkey_list_head = ((void *)0);
  krb5_keylist_node * * mkey_list_node;
  krb5_key_data * key_data;
  krb5_mkey_aux_node * mkey_aux_data_list = ((void *)0);
  krb5_mkey_aux_node * aux_data_entry;
  int i;
  if (mkeys_list == ((void *)0))
    return (22);
  memset(&cur_mkey, 0, (sizeof((cur_mkey))));
  retval = krb5_db_get_principal(context, mprinc, 0, &master_entry);
  if (retval == (-1780008443L))
    return ((-1780008432L));
  if (retval)
    return (retval);
  if (master_entry->n_key_data == 0) {
    retval = (-1780008432L);
    goto clean_n_exit;
  }
  if (mkey->enctype == master_entry->key_data[0].key_data_type[0]) {
    if (krb5_dbe_decrypt_key_data(context, mkey, &master_entry->key_data[0], &cur_mkey, ((void *)0)) == 0) {
      found_key = 1;
    }
  }
  if (!found_key) {
    if ((retval = krb5_dbe_lookup_mkey_aux(context, master_entry, &mkey_aux_data_list)))
      goto clean_n_exit;
    for (aux_data_entry = mkey_aux_data_list; aux_data_entry != ((void *)0); aux_data_entry = aux_data_entry->next) {
      if (krb5_dbe_decrypt_key_data(context, mkey, &aux_data_entry->latest_mkey, &cur_mkey, ((void *)0)) == 0) {
        found_key = 1;
        break;
      }
    }
    if (found_key != 1) {
      krb5_set_error_message(context, (-1780008431L), dcgettext("mit-krb5", "Unable to decrypt latest master key with the provided master key\x0a", 5));
      retval = (-1780008431L);
      goto clean_n_exit;
    }
  }
  mkey_list_head = (krb5_keylist_node *)malloc((sizeof(krb5_keylist_node)));
  if (mkey_list_head == ((void *)0)) {
    retval = 12;
    goto clean_n_exit;
  }
  memset(mkey_list_head, 0, (sizeof(krb5_keylist_node)));
  mkey_list_head->kvno = master_entry->key_data[0].key_data_kvno;
  mkey_list_head->keyblock = cur_mkey;
  mkey_list_node = &mkey_list_head->next;
  for (i = 1; i < master_entry->n_key_data; i++) {
    if (*mkey_list_node == ((void *)0)) {
      *mkey_list_node = (krb5_keylist_node *)malloc((sizeof(krb5_keylist_node)));
      if (*mkey_list_node == ((void *)0)) {
        retval = 12;
        goto clean_n_exit;
      }
      memset(*mkey_list_node, 0, (sizeof(krb5_keylist_node)));
    }
    key_data = &master_entry->key_data[i];
    retval = krb5_dbe_decrypt_key_data(context, &cur_mkey, key_data, &((*mkey_list_node)->keyblock), ((void *)0));
    if (retval)
      goto clean_n_exit;
    (*mkey_list_node)->kvno = key_data->key_data_kvno;
    mkey_list_node = &((*mkey_list_node)->next);
  }
  *mkeys_list = mkey_list_head;
  clean_n_exit:
  krb5_db_free_principal(context, master_entry);
  krb5_dbe_free_mkey_aux_list(context, mkey_aux_data_list);
  if (retval != 0)
    krb5_dbe_free_key_list(context, mkey_list_head);
  return retval;
}

c_fn krb5_error_code krb5_db_def_rename_principal(krb5_context kcontext, krb5_const_principal source, krb5_const_principal target) {
  krb5_db_entry * kdb = ((void *)0);
  krb5_principal oldprinc;
  krb5_error_code ret;
  if (source == ((void *)0) || target == ((void *)0))
    return 22;
  ret = krb5_db_get_principal(kcontext, source, 0, &kdb);
  if (ret)
    goto cleanup;
  ret = krb5_dbe_specialize_salt(kcontext, kdb);
  if (ret)
    goto cleanup;
  oldprinc = kdb->princ;
  kdb->princ = (krb5_principal)target;
  ret = krb5_db_put_principal(kcontext, kdb);
  kdb->princ = oldprinc;
  if (ret)
    goto cleanup;
  ret = krb5_db_delete_principal(kcontext, (krb5_principal)source);
  cleanup:
  krb5_db_free_principal(kcontext, kdb);
  return ret;
}

c_tu_end sourceTU

end Krb5.LibKdb.KdbDefault
