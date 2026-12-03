import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibKrb5Ccache.CcFile

open C99

c_tu_begin sourceTU "src/lib/krb5/ccache/cc_file.c"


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

c_typedef __off_t off_t;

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

c_pp "extern FILE * fdopen(int, const char *) __attribute__((nothrow, malloc));"
c_proto extern FILE * fdopen(int __fd, const char * __modes);

c_pp "extern int fprintf(FILE *restrict, const char *restrict, ...) __attribute__((nonnull(1)));"
c_proto extern int fprintf(FILE * __stream, const char * __format, ...);

c_pp "extern int snprintf(char *restrict, size_t, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int snprintf(char * __s, size_t __maxlen, const char * __format, ...);

c_pp "extern int asprintf(char **restrict, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int asprintf(char * * __ptr, const char * __fmt, ...);

c_pp "extern unsigned long fread(void *restrict, size_t, size_t, FILE *restrict) __attribute__((nonnull(4)));"
c_proto extern unsigned long fread(void * __ptr, size_t __size, size_t __n, FILE * __stream);

c_pp "extern int fseek(FILE *, long, int) __attribute__((nonnull(1)));"
c_proto extern int fseek(FILE * __stream, long __off, int __whence);

c_pp "extern long ftell(FILE *) __attribute__((nonnull(1)));"
c_proto extern long ftell(FILE * __stream);

c_pp "extern int ferror(FILE *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int ferror(FILE * __stream);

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

c_pp "extern int open(const char *, int, ...) __attribute__((nonnull(1)));"
c_proto extern int open(const char * __file, int __oflag, ...);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_typedef __socklen_t socklen_t;

c_pp "extern __off_t lseek(int, __off_t, int) __attribute__((nothrow));"
c_proto extern __off_t lseek(int __fd, __off_t __offset, int __whence);

c_proto extern int close(int __fd);

c_proto extern ssize_t read(int __fd, void * __buf, size_t __nbytes);

c_proto extern ssize_t write(int __fd, const void * __buf, size_t __n);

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

c_proto krb5_error_code krb5_cc_start_seq_get(krb5_context context, krb5_ccache cache, krb5_cc_cursor * cursor);

c_proto krb5_error_code krb5_cc_next_cred(krb5_context context, krb5_ccache cache, krb5_cc_cursor * cursor, krb5_creds * creds);

c_proto krb5_error_code krb5_cc_end_seq_get(krb5_context context, krb5_ccache cache, krb5_cc_cursor * cursor);

c_proto krb5_error_code krb5_cc_resolve(krb5_context context, const char * name, krb5_ccache * cache);

c_proto const char * krb5_cc_default_name(krb5_context context);

c_proto void krb5_free_principal(krb5_context context, krb5_principal val);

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

c_proto void k5_buf_init_dynamic(struct k5buf * buf);

c_proto void k5_buf_init_dynamic_zap(struct k5buf * buf);

c_proto void k5_buf_add_len(struct k5buf * buf, const void * data, size_t len);

c_proto void * k5_buf_get_space(struct k5buf * buf, size_t len);

c_proto void k5_buf_truncate(struct k5buf * buf, size_t len);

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

c_pp "extern int stat(const char *restrict, struct stat *restrict) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern int stat(const char * __file, struct stat * __buf);

c_pp "extern int fstat(int, struct stat *) __attribute__((nothrow, nonnull(2)));"
c_proto extern int fstat(int __fd, struct stat * __buf);

c_pp "extern int fchmod(int, __mode_t) __attribute__((nothrow));"
c_proto extern int fchmod(int __fd, __mode_t __mode);

c_proto krb5_error_code krb5_lock_file(krb5_context arg0, int arg1, int arg2);

c_proto krb5_error_code krb5_unlock_file(krb5_context arg0, int arg1);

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

c_proto unsigned int krb5_get_notification_message(void);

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

c_proto krb5_error_code k5_cc_retrieve_cred_default(krb5_context arg0, krb5_ccache arg1, krb5_flags arg2, krb5_creds * arg3, krb5_creds * arg4);

c_proto krb5_boolean krb5int_cc_creds_match_request(krb5_context arg0, krb5_flags whichfields, krb5_creds * mcreds, krb5_creds * creds);

c_struct _k5_cc_mutex {
  k5_mutex_t lock;
  krb5_context owner;
  krb5_int32 refcount;
};

c_typedef struct _k5_cc_mutex k5_cc_mutex;

c_proto krb5_error_code k5_cc_mutex_init(k5_cc_mutex * m);

c_proto void k5_cc_mutex_assert_locked(krb5_context context, k5_cc_mutex * m);

c_proto void k5_cc_mutex_assert_unlocked(krb5_context context, k5_cc_mutex * m);

c_proto void k5_cc_mutex_lock(krb5_context context, k5_cc_mutex * m);

c_proto void k5_cc_mutex_unlock(krb5_context context, k5_cc_mutex * m);

c_global extern k5_cc_mutex krb5int_cc_file_mutex;

c_proto krb5_error_code krb5int_fcc_new_unique(krb5_context context, char * template, krb5_ccache * id);

c_proto krb5_error_code k5_unmarshal_cred(const unsigned char * data, size_t len, int version, krb5_creds * creds);

c_proto krb5_error_code k5_unmarshal_princ(const unsigned char * data, size_t len, int version, krb5_principal * princ_out);

c_proto void k5_marshal_cred(struct k5buf * buf, int version, krb5_creds * creds);

c_proto void k5_marshal_princ(struct k5buf * buf, int version, krb5_principal princ);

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

c_global extern const krb5_cc_ops krb5_cc_file_ops;

c_proto krb5_error_code krb5_change_cache(void);

c_proto static krb5_error_code interpret_errno(krb5_context arg0, int arg1);

c_struct fcc_data_st {
  k5_cc_mutex lock;
  char * filename;
};

c_typedef struct fcc_data_st fcc_data;

c_struct krb5_fcc_ptcursor_data {
  krb5_boolean first;
};

c_struct _krb5_fcc_cursor {
  FILE * fp;
  int version;
};

c_typedef struct _krb5_fcc_cursor krb5_fcc_cursor;

c_global k5_cc_mutex krb5int_cc_file_mutex = { { .__data = { 0, 0, 0, 0, PTHREAD_MUTEX_TIMED_NP, 0, 0, { ((void *)0), ((void *)0) } } }, ((void *)0), 0 };

c_fn static krb5_error_code set_errmsg_filename(krb5_context context, krb5_error_code ret, const char * fname) {
  if (!ret)
    return 0;
  krb5_set_error_message(context, ret, "%s (filename: %s)", error_message(ret), fname);
  return ret;
}

c_fn static krb5_error_code get_size(krb5_context context, FILE * fp, size_t * size_out) {
  struct stat sb;
  *size_out = 0;
  if (fstat(fileno(fp), &sb) == -1)
    return interpret_errno(context, (*__errno_location()));
  if ((sizeof(off_t)) > (sizeof(size_t)) && sb.st_size > (off_t)(18446744073709551615UL))
    *size_out = (18446744073709551615UL);
  else
    *size_out = sb.st_size;
  return 0;
}

c_fn static krb5_error_code read_bytes(krb5_context context, FILE * fp, void * buf, size_t len) {
  size_t nread;
  nread = fread(buf, 1, len, fp);
  if (nread < len)
    return ferror(fp) ? (*__errno_location()) : (-1765328242L);
  return 0;
}

c_fn static krb5_error_code read32(krb5_context context, FILE * fp, int version, struct k5buf * buf, uint32_t * out) {
  krb5_error_code ret;
  char bytes[4];
  ret = read_bytes(context, fp, bytes, 4);
  if (ret)
    return ret;
  if (buf != ((void *)0))
    k5_buf_add_len(buf, bytes, 4);
  *out = (version < 3) ? load_32_n(bytes) : load_32_be(bytes);
  return 0;
}

c_fn static krb5_error_code read16(krb5_context context, FILE * fp, int version, uint16_t * out) {
  krb5_error_code ret;
  char bytes[2];
  ret = read_bytes(context, fp, bytes, 2);
  if (ret)
    return ret;
  *out = (version < 3) ? load_16_n(bytes) : load_16_be(bytes);
  return 0;
}

c_fn static krb5_error_code load_bytes(krb5_context context, FILE * fp, size_t len, struct k5buf * buf) {
  void * ptr;
  ptr = k5_buf_get_space(buf, len);
  return (ptr == ((void *)0)) ? (-1765328186L) : read_bytes(context, fp, ptr, len);
}

c_fn static krb5_error_code load_data(krb5_context context, FILE * fp, int version, size_t maxsize, struct k5buf * buf) {
  krb5_error_code ret;
  uint32_t count;
  ret = read32(context, fp, version, buf, &count);
  if (ret)
    return ret;
  if (count > maxsize)
    return (-1765328185L);
  return load_bytes(context, fp, count, buf);
}

c_fn static krb5_error_code load_principal(krb5_context context, FILE * fp, int version, size_t maxsize, struct k5buf * buf) {
  krb5_error_code ret;
  uint32_t count;
  if (version > 1) {
    ret = load_bytes(context, fp, 4, buf);
    if (ret)
      return ret;
  }
  ret = read32(context, fp, version, buf, &count);
  if (ret)
    return ret;
  if (version != 1)
    count++;
  while (count.- > 0) {
    ret = load_data(context, fp, version, maxsize, buf);
    if (ret)
      return ret;
  }
  return 0;
}

c_fn static krb5_error_code load_cred(krb5_context context, FILE * fp, int version, size_t maxsize, struct k5buf * buf) {
  krb5_error_code ret;
  uint32_t count;
  uint32_t i;
  ret = load_principal(context, fp, version, maxsize, buf);
  if (ret)
    return ret;
  ret = load_principal(context, fp, version, maxsize, buf);
  if (ret)
    return ret;
  ret = load_bytes(context, fp, (version == 3) ? 4 : 2, buf);
  if (ret)
    return ret;
  ret = load_data(context, fp, version, maxsize, buf);
  if (ret)
    return ret;
  ret = load_bytes(context, fp, 4 * 4 + 1 + 4, buf);
  if (ret)
    return ret;
  for (i = 0; i < 2; i++) {
    ret = read32(context, fp, version, buf, &count);
    if (ret)
      return ret;
    while (count.- > 0) {
      ret = load_bytes(context, fp, 2, buf);
      if (ret)
        return ret;
      ret = load_data(context, fp, version, maxsize, buf);
      if (ret)
        return ret;
    }
  }
  ret = load_data(context, fp, version, maxsize, buf);
  if (ret)
    return ret;
  return load_data(context, fp, version, maxsize, buf);
}

c_fn static krb5_error_code read_principal(krb5_context context, FILE * fp, int version, krb5_principal * princ) {
  krb5_error_code ret;
  struct k5buf buf;
  size_t maxsize;
  *princ = ((void *)0);
  k5_buf_init_dynamic(&buf);
  ret = get_size(context, fp, &maxsize);
  if (ret)
    goto cleanup;
  ret = load_principal(context, fp, version, maxsize, &buf);
  if (ret)
    goto cleanup;
  ret = k5_buf_status(&buf);
  if (ret)
    goto cleanup;
  ret = k5_unmarshal_princ(buf.data, buf.len, version, princ);
  cleanup:
  k5_buf_free(&buf);
  return ret;
}

c_fn static krb5_error_code open_cache_file(krb5_context context, const char * filename, krb5_boolean writable, FILE * * fp_out) {
  krb5_error_code ret;
  int fd;
  int flags;
  int lockmode;
  FILE * fp;
  *fp_out = ((void *)0);
  flags = writable ? (2 | 1024) : 0;
  fd = open(filename, flags | 0 | 524288, 384);
  if (fd == -1)
    return interpret_errno(context, (*__errno_location()));
  ((void)fcntl((fd), 2, 1));
  lockmode = writable ? 2 : 1;
  ret = krb5_lock_file(context, fd, lockmode);
  if (ret) {
    (void)close(fd);
    return ret;
  }
  fp = fdopen(fd, writable ? "r+b" : "rb");
  if (fp == ((void *)0)) {
    (void)krb5_unlock_file(context, fd);
    (void)close(fd);
    return (-1765328186L);
  }
  *fp_out = fp;
  return 0;
}

c_fn static krb5_error_code close_cache_file(krb5_context context, FILE * fp) {
  int st;
  krb5_error_code ret;
  if (fp == ((void *)0))
    return 0;
  ret = krb5_unlock_file(context, fileno(fp));
  st = fclose(fp);
  if (ret)
    return ret;
  return st ? interpret_errno(context, (*__errno_location())) : 0;
}

c_fn static krb5_error_code read_header(krb5_context context, FILE * fp, int * version_out) {
  krb5_error_code ret;
  krb5_os_context os_ctx = &context->os_context;
  uint16_t fields_len;
  uint16_t tag;
  uint16_t flen;
  uint32_t time_offset;
  uint32_t usec_offset;
  char i16buf[2];
  int version;
  *version_out = 0;
  ret = read_bytes(context, fp, i16buf, 2);
  if (ret)
    return (-1765328185L);
  version = load_16_be(i16buf) - 1280;
  if (version < 1 || version > 4)
    return (-1765328172L);
  *version_out = version;
  if (version < 4)
    return 0;
  if (read16(context, fp, version, &fields_len))
    return (-1765328185L);
  while (fields_len) {
    if (fields_len < 4 || read16(context, fp, version, &tag) || read16(context, fp, version, &flen) || flen > fields_len - 4)
      return (-1765328185L);
    switch (tag) {
    case 1:
      if (flen != 8 || read32(context, fp, version, ((void *)0), &time_offset) || read32(context, fp, version, ((void *)0), &usec_offset))
        return (-1765328185L);
    if (!(context->library_options & 1) || (os_ctx->os_flags & 1))
      break;
    os_ctx->time_offset = time_offset;
    os_ctx->usec_offset = usec_offset;
    os_ctx->os_flags = ((os_ctx->os_flags & ~2) | 1);
    break;
    default:
      if (flen && fseek(fp, flen, 1) != 0)
        return (-1765328185L);
    break;
    }
    fields_len -= (4 + flen);
  }
  return 0;
}

c_fn static void marshal_header(krb5_context context, struct k5buf * buf, krb5_principal princ) {
  krb5_os_context os_ctx = &context->os_context;
  int version = context->fcc_default_format - 1280;
  uint16_t fields_len;
  version = context->fcc_default_format - 1280;
  k5_buf_add_uint16_be(buf, 1280 + version);
  if (version >= 4) {
    fields_len = 0;
    if (os_ctx->os_flags & 1)
      fields_len += 12;
    k5_buf_add_uint16_be(buf, fields_len);
    if (os_ctx->os_flags & 1) {
      k5_buf_add_uint16_be(buf, 1);
      k5_buf_add_uint16_be(buf, 8);
      k5_buf_add_uint32_be(buf, os_ctx->time_offset);
      k5_buf_add_uint32_be(buf, os_ctx->usec_offset);
    }
  }
  k5_marshal_princ(buf, version, princ);
}

c_fn static krb5_error_code fcc_initialize(krb5_context context, krb5_ccache id, krb5_principal princ) {
  krb5_error_code ret;
  fcc_data * data = id->data;
  ssize_t nwritten;
  int st;
  int flags;
  int fd = -1;
  struct k5buf buf = { K5BUF_ERROR, 0, 0, 0 };
  krb5_boolean file_locked = 0;
  k5_cc_mutex_lock(context, &data->lock);
  unlink(data->filename);
  flags = 64 | 128 | 2 | 0 | 524288;
  fd = open(data->filename, flags, 384);
  if (fd == -1) {
    ret = interpret_errno(context, (*__errno_location()));
    goto cleanup;
  }
  ((void)fcntl((fd), 2, 1));
  st = fchmod(fd, 256 | 128);
  if (st == -1) {
    ret = interpret_errno(context, (*__errno_location()));
    goto cleanup;
  }
  ret = krb5_lock_file(context, fd, 2);
  if (ret)
    goto cleanup;
  file_locked = 1;
  k5_buf_init_dynamic(&buf);
  marshal_header(context, &buf, princ);
  ret = k5_buf_status(&buf);
  if (ret)
    goto cleanup;
  nwritten = write(fd, buf.data, buf.len);
  if (nwritten == -1)
    ret = interpret_errno(context, (*__errno_location()));
  if ((size_t)nwritten != buf.len)
    ret = (-1765328191L);
  cleanup:
  k5_buf_free(&buf);
  if (file_locked)
    krb5_unlock_file(context, fd);
  if (fd != -1)
    close(fd);
  k5_cc_mutex_unlock(context, &data->lock);
  krb5_change_cache();
  return set_errmsg_filename(context, ret, data->filename);
}

c_fn static void free_fccdata(krb5_context context, fcc_data * data) {
  k5_cc_mutex_assert_unlocked(context, &data->lock);
  free(data->filename);
  (k5_os_mutex_destroy(&(&data->lock)->lock));
  ;
  free(data);
}

c_fn static krb5_error_code fcc_close(krb5_context context, krb5_ccache id) {
  free_fccdata(context, id->data);
  free(id);
  return 0;
}

c_fn static krb5_error_code fcc_destroy(krb5_context context, krb5_ccache id) {
  krb5_error_code ret = 0;
  fcc_data * data = id->data;
  int st;
  int fd;
  struct stat buf;
  unsigned long i;
  unsigned long size;
  unsigned int wlen;
  char zeros[8192];
  k5_cc_mutex_lock(context, &data->lock);
  fd = open(data->filename, 2 | 0 | 524288, 0);
  if (fd < 0) {
    ret = interpret_errno(context, (*__errno_location()));
    goto cleanup;
  }
  ((void)fcntl((fd), 2, 1));
  st = unlink(data->filename);
  if (st < 0) {
    ret = interpret_errno(context, (*__errno_location()));
    (void)close(fd);
    goto cleanup;
  }
  st = fstat(fd, &buf);
  if (st < 0) {
    ret = interpret_errno(context, (*__errno_location()));
    (void)close(fd);
    goto cleanup;
  }
  size = (unsigned long)buf.st_size;
  memset(zeros, 0, 8192);
  for (i = 0; i < size / 8192; i++) {
    if (write(fd, zeros, 8192) < 0) {
      ret = interpret_errno(context, (*__errno_location()));
      (void)close(fd);
      goto cleanup;
    }
  }
  wlen = size % 8192;
  if (write(fd, zeros, wlen) < 0) {
    ret = interpret_errno(context, (*__errno_location()));
    (void)close(fd);
    goto cleanup;
  }
  st = close(fd);
  if (st)
    ret = interpret_errno(context, (*__errno_location()));
  cleanup:
  (void)set_errmsg_filename(context, ret, data->filename);
  k5_cc_mutex_unlock(context, &data->lock);
  free_fccdata(context, data);
  free(id);
  krb5_change_cache();
  return ret;
}

c_global extern const krb5_cc_ops krb5_fcc_ops;

c_fn static krb5_error_code fcc_resolve(krb5_context context, krb5_ccache * id, const char * residual) {
  krb5_ccache lid;
  krb5_error_code ret;
  fcc_data * data;
  data = malloc((sizeof(fcc_data)));
  if (data == ((void *)0))
    return (-1765328186L);
  data->filename = strdup(residual);
  if (data->filename == ((void *)0)) {
    free(data);
    return (-1765328186L);
  }
  ret = k5_cc_mutex_init(&data->lock);
  if (ret) {
    free(data->filename);
    free(data);
    return ret;
  }
  lid = malloc((sizeof(struct _krb5_ccache)));
  if (lid == ((void *)0)) {
    free_fccdata(context, data);
    return (-1765328186L);
  }
  lid->ops = &krb5_fcc_ops;
  lid->data = data;
  lid->magic = (-1760647380L);
  *id = lid;
  return 0;
}

c_fn static krb5_error_code fcc_start_seq_get(krb5_context context, krb5_ccache id, krb5_cc_cursor * cursor) {
  krb5_fcc_cursor * fcursor = ((void *)0);
  krb5_error_code ret;
  krb5_principal princ = ((void *)0);
  fcc_data * data = id->data;
  FILE * fp = ((void *)0);
  int version;
  k5_cc_mutex_lock(context, &data->lock);
  fcursor = malloc((sizeof(krb5_fcc_cursor)));
  if (fcursor == ((void *)0)) {
    ret = (-1765328186L);
    goto cleanup;
  }
  ret = open_cache_file(context, data->filename, 0, &fp);
  if (ret)
    goto cleanup;
  ret = read_header(context, fp, &version);
  if (ret)
    goto cleanup;
  ret = read_principal(context, fp, version, &princ);
  if (ret)
    goto cleanup;
  (void)krb5_unlock_file(context, fileno(fp));
  fcursor->fp = fp;
  fp = ((void *)0);
  fcursor->version = version;
  *cursor = (krb5_cc_cursor)fcursor;
  fcursor = ((void *)0);
  cleanup:
  (void)close_cache_file(context, fp);
  free(fcursor);
  krb5_free_principal(context, princ);
  k5_cc_mutex_unlock(context, &data->lock);
  return set_errmsg_filename(context, ret, data->filename);
}

c_fn static inline krb5_boolean cred_removed(krb5_creds * c) {
  return c->times.endtime == 0 && c->times.authtime != 0;
}

c_fn static krb5_error_code fcc_next_cred(krb5_context context, krb5_ccache id, krb5_cc_cursor * cursor, krb5_creds * creds) {
  krb5_error_code ret;
  krb5_fcc_cursor * fcursor = *cursor;
  fcc_data * data = id->data;
  struct k5buf buf;
  size_t maxsize;
  krb5_boolean file_locked = 0;
  memset(creds, 0, (sizeof((*creds))));
  k5_cc_mutex_lock(context, &data->lock);
  k5_buf_init_dynamic_zap(&buf);
  ret = krb5_lock_file(context, fileno(fcursor->fp), 1);
  if (ret)
    goto cleanup;
  file_locked = 1;
  for (; ; ) {
    ret = get_size(context, fcursor->fp, &maxsize);
    if (ret)
      goto cleanup;
    ret = load_cred(context, fcursor->fp, fcursor->version, maxsize, &buf);
    if (ret)
      goto cleanup;
    ret = k5_buf_status(&buf);
    if (ret)
      goto cleanup;
    ret = k5_unmarshal_cred(buf.data, buf.len, fcursor->version, creds);
    if (ret)
      goto cleanup;
    if (!cred_removed(creds))
      break;
    k5_buf_truncate(&buf, 0);
    krb5_free_cred_contents(context, creds);
  }
  cleanup:
  if (file_locked)
    (void)krb5_unlock_file(context, fileno(fcursor->fp));
  k5_cc_mutex_unlock(context, &data->lock);
  k5_buf_free(&buf);
  return set_errmsg_filename(context, ret, data->filename);
}

c_fn static krb5_error_code fcc_end_seq_get(krb5_context context, krb5_ccache id, krb5_cc_cursor * cursor) {
  krb5_fcc_cursor * fcursor = *cursor;
  (void)fclose(fcursor->fp);
  free(fcursor);
  *cursor = ((void *)0);
  return 0;
}

c_fn krb5_error_code krb5int_fcc_new_unique(krb5_context context, char * template, krb5_ccache * id) {
  krb5_ccache lid;
  int fd;
  krb5_error_code ret;
  fcc_data * data;
  char fcc_fvno[2];
  int16_t fcc_flen = 0;
  int errsave;
  int cnt;
  fd = mkstemp(template);
  if (fd == -1)
    return interpret_errno(context, (*__errno_location()));
  ((void)fcntl((fd), 2, 1));
  data = malloc((sizeof(fcc_data)));
  if (data == ((void *)0)) {
    close(fd);
    unlink(template);
    return (-1765328186L);
  }
  data->filename = strdup(template);
  if (data->filename == ((void *)0)) {
    free(data);
    close(fd);
    unlink(template);
    return (-1765328186L);
  }
  ret = k5_cc_mutex_init(&data->lock);
  if (ret) {
    free(data->filename);
    free(data);
    close(fd);
    unlink(template);
    return ret;
  }
  k5_cc_mutex_lock(context, &data->lock);
  fchmod(fd, 256 | 128);
  store_16_be(context->fcc_default_format, fcc_fvno);
  cnt = write(fd, &fcc_fvno, 2);
  if (cnt != 2) {
    errsave = (*__errno_location());
    (void)close(fd);
    (void)unlink(data->filename);
    ret = (cnt == -1) ? interpret_errno(context, errsave) : (-1765328191L);
    goto err_out;
  }
  if (context->fcc_default_format == 1280 + 4) {
    cnt = write(fd, &fcc_flen, (sizeof((fcc_flen))));
    if (cnt != (sizeof((fcc_flen)))) {
      errsave = (*__errno_location());
      (void)close(fd);
      (void)unlink(data->filename);
      ret = (cnt == -1) ? interpret_errno(context, errsave) : (-1765328191L);
      goto err_out;
    }
  }
  if (close(fd) == -1) {
    errsave = (*__errno_location());
    (void)unlink(data->filename);
    ret = interpret_errno(context, errsave);
    goto err_out;
  }
  k5_cc_mutex_assert_locked(context, &data->lock);
  k5_cc_mutex_unlock(context, &data->lock);
  lid = malloc((sizeof((*lid))));
  if (lid == ((void *)0)) {
    free_fccdata(context, data);
    return (-1765328186L);
  }
  lid->ops = &krb5_fcc_ops;
  lid->data = data;
  lid->magic = (-1760647380L);
  *id = lid;
  krb5_change_cache();
  return 0;
  err_out:
  (void)set_errmsg_filename(context, ret, data->filename);
  k5_cc_mutex_unlock(context, &data->lock);
  (k5_os_mutex_destroy(&(&data->lock)->lock));
  ;
  free(data->filename);
  free(data);
  return ret;
}

c_fn static krb5_error_code fcc_generate_new(krb5_context context, krb5_ccache * id) {
  char scratch[16];
  (void)snprintf(scratch, (sizeof((scratch))), "%sXXXXXX", "/tmp/tkt");
  return krb5int_fcc_new_unique(context, scratch, id);
}

c_fn static const char * fcc_get_name(krb5_context context, krb5_ccache id) {
  return ((fcc_data *)id->data)->filename;
}

c_fn static krb5_error_code fcc_get_principal(krb5_context context, krb5_ccache id, krb5_principal * princ) {
  krb5_error_code ret;
  fcc_data * data = id->data;
  FILE * fp = ((void *)0);
  int version;
  k5_cc_mutex_lock(context, &data->lock);
  ret = open_cache_file(context, data->filename, 0, &fp);
  if (ret)
    goto cleanup;
  ret = read_header(context, fp, &version);
  if (ret)
    goto cleanup;
  ret = read_principal(context, fp, version, princ);
  cleanup:
  (void)close_cache_file(context, fp);
  k5_cc_mutex_unlock(context, &data->lock);
  return set_errmsg_filename(context, ret, data->filename);
}

c_fn static krb5_error_code fcc_retrieve(krb5_context context, krb5_ccache id, krb5_flags whichfields, krb5_creds * mcreds, krb5_creds * creds) {
  krb5_error_code ret;
  ret = k5_cc_retrieve_cred_default(context, id, whichfields, mcreds, creds);
  return set_errmsg_filename(context, ret, ((fcc_data *)id->data)->filename);
}

c_fn static krb5_error_code fcc_store(krb5_context context, krb5_ccache id, krb5_creds * creds) {
  krb5_error_code ret;
  krb5_error_code ret2;
  fcc_data * data = id->data;
  FILE * fp = ((void *)0);
  int version;
  struct k5buf buf = { K5BUF_ERROR, 0, 0, 0 };
  ssize_t nwritten;
  k5_cc_mutex_lock(context, &data->lock);
  ret = open_cache_file(context, data->filename, 1, &fp);
  if (ret)
    goto cleanup;
  ret = read_header(context, fp, &version);
  if (ret)
    goto cleanup;
  k5_buf_init_dynamic_zap(&buf);
  k5_marshal_cred(&buf, version, creds);
  ret = k5_buf_status(&buf);
  if (ret)
    goto cleanup;
  nwritten = write(fileno(fp), buf.data, buf.len);
  if (nwritten == -1)
    ret = interpret_errno(context, (*__errno_location()));
  if ((size_t)nwritten != buf.len)
    ret = (-1765328191L);
  krb5_change_cache();
  cleanup:
  k5_buf_free(&buf);
  ret2 = close_cache_file(context, fp);
  k5_cc_mutex_unlock(context, &data->lock);
  return set_errmsg_filename(context, ret ? ret : ret2, data->filename);
}

c_fn static krb5_error_code delete_cred(krb5_context context, krb5_ccache cache, krb5_cc_cursor * cursor, krb5_creds * cred) {
  krb5_error_code ret;
  krb5_fcc_cursor * fcursor = *cursor;
  fcc_data * data = cache->data;
  struct k5buf expected = { K5BUF_ERROR, 0, 0, 0 };
  struct k5buf overwrite = { K5BUF_ERROR, 0, 0, 0 };
  int fd = -1;
  uint8_t * on_disk = ((void *)0);
  ssize_t rwret;
  off_t start_offset;
  k5_buf_init_dynamic_zap(&expected);
  k5_buf_init_dynamic_zap(&overwrite);
  k5_marshal_cred(&expected, fcursor->version, cred);
  ret = k5_buf_status(&expected);
  if (ret)
    goto cleanup;
  cred->times.endtime = 0;
  cred->times.authtime = -1;
  if (data_eq_string(cred->server->realm, "X-CACHECONF:"))
    memcpy(cred->server->realm.data, "X-RMED-CONF:", 12);
  k5_marshal_cred(&overwrite, fcursor->version, cred);
  ret = k5_buf_status(&overwrite);
  if (ret)
    goto cleanup;
  if (expected.len != overwrite.len) {
    ret = (-1765328185L);
    goto cleanup;
  }
  fd = open(data->filename, 2 | 0 | 524288);
  if (fd == -1) {
    ret = interpret_errno(context, (*__errno_location()));
    goto cleanup;
  }
  start_offset = ftell(fcursor->fp);
  if (start_offset == -1) {
    ret = interpret_errno(context, (*__errno_location()));
    goto cleanup;
  }
  start_offset -= expected.len;
  if (lseek(fd, start_offset, 0) == -1) {
    ret = interpret_errno(context, (*__errno_location()));
    goto cleanup;
  }
  on_disk = k5alloc(expected.len, &ret);
  if (ret != 0)
    goto cleanup;
  rwret = read(fd, on_disk, expected.len);
  if (rwret < 0) {
    ret = interpret_errno(context, (*__errno_location()));
    goto cleanup;
  } else
    if ((size_t)rwret != expected.len) {
      ret = (-1765328185L);
      goto cleanup;
    }
  if (memcmp(on_disk, expected.data, expected.len) != 0)
    goto cleanup;
  if (lseek(fd, start_offset, 0) == -1) {
    ret = interpret_errno(context, (*__errno_location()));
    goto cleanup;
  }
  rwret = write(fd, overwrite.data, overwrite.len);
  if (rwret < 0) {
    ret = interpret_errno(context, (*__errno_location()));
    goto cleanup;
  }
  cleanup:
  if (fd >= 0)
    close(fd);
  zapfree(on_disk, expected.len);
  k5_buf_free(&expected);
  k5_buf_free(&overwrite);
  return ret;
}

c_fn static krb5_error_code fcc_remove_cred(krb5_context context, krb5_ccache cache, krb5_flags flags, krb5_creds * creds) {
  krb5_error_code ret;
  krb5_cc_cursor cursor;
  krb5_creds cur;
  ret = krb5_cc_start_seq_get(context, cache, &cursor);
  if (ret)
    return ret;
  for (; ; ) {
    ret = krb5_cc_next_cred(context, cache, &cursor, &cur);
    if (ret)
      break;
    if (krb5int_cc_creds_match_request(context, flags, creds, &cur))
      ret = delete_cred(context, cache, &cursor, &cur);
    krb5_free_cred_contents(context, &cur);
    if (ret)
      break;
  }
  krb5_cc_end_seq_get(context, cache, &cursor);
  return (ret == (-1765328242L)) ? 0 : ret;
}

c_fn static krb5_error_code fcc_set_flags(krb5_context context, krb5_ccache id, krb5_flags flags) {
  return 0;
}

c_fn static krb5_error_code fcc_get_flags(krb5_context context, krb5_ccache id, krb5_flags * flags) {
  *flags = 0;
  return 0;
}

c_fn static krb5_error_code fcc_ptcursor_new(krb5_context context, krb5_cc_ptcursor * cursor) {
  krb5_cc_ptcursor n = ((void *)0);
  struct krb5_fcc_ptcursor_data * cdata = ((void *)0);
  *cursor = ((void *)0);
  n = malloc((sizeof((*n))));
  if (n == ((void *)0))
    return 12;
  n->ops = &krb5_fcc_ops;
  cdata = malloc((sizeof((*cdata))));
  if (cdata == ((void *)0)) {
    free(n);
    return 12;
  }
  cdata->first = 1;
  n->data = cdata;
  *cursor = n;
  return 0;
}

c_fn static krb5_error_code fcc_ptcursor_next(krb5_context context, krb5_cc_ptcursor cursor, krb5_ccache * cache_out) {
  krb5_error_code ret;
  struct krb5_fcc_ptcursor_data * cdata = cursor->data;
  const char * defname;
  const char * residual;
  krb5_ccache cache;
  struct stat sb;
  *cache_out = ((void *)0);
  if (!cdata->first)
    return 0;
  cdata->first = 0;
  defname = krb5_cc_default_name(context);
  if (!defname)
    return 0;
  if (strncmp(defname, "FILE:", 5) == 0)
    residual = defname + 5;
  else
    if ((const char *)(strchr(defname, ':')) == ((void *)0) || (((defname[0] >= 'A' && defname[0] <= 'Z') || (defname[0] >= 'a' && defname[0] <= 'z')) && defname[1] == ':' && (const char *)(strchr(defname + 2, ':')) == ((void *)0)))
      residual = defname;
    else
      return 0;
  if (stat(residual, &sb) != 0)
    return 0;
  ret = krb5_cc_resolve(context, defname, &cache);
  if (ret)
    return set_errmsg_filename(context, ret, defname);
  *cache_out = cache;
  return 0;
}

c_fn static krb5_error_code fcc_ptcursor_free(krb5_context context, krb5_cc_ptcursor * cursor) {
  if (*cursor == ((void *)0))
    return 0;
  free((*cursor)->data);
  free(*cursor);
  *cursor = ((void *)0);
  return 0;
}

c_fn static krb5_error_code fcc_lock(krb5_context context, krb5_ccache id) {
  fcc_data * data = id->data;
  k5_cc_mutex_lock(context, &data->lock);
  return 0;
}

c_fn static krb5_error_code fcc_unlock(krb5_context context, krb5_ccache id) {
  fcc_data * data = id->data;
  k5_cc_mutex_unlock(context, &data->lock);
  return 0;
}

c_fn static krb5_error_code fcc_replace(krb5_context context, krb5_ccache id, krb5_principal princ, krb5_creds * * creds) {
  krb5_error_code ret;
  fcc_data * data = id->data;
  char * tmpname = ((void *)0);
  int i;
  int st;
  int fd = -1;
  int version = context->fcc_default_format - 1280;
  ssize_t nwritten;
  struct k5buf buf = { K5BUF_ERROR, 0, 0, 0 };
  krb5_boolean tmpfile_exists = 0;
  if (asprintf(&tmpname, "%s.XXXXXX", data->filename) < 0)
    return 12;
  fd = mkstemp(tmpname);
  if (fd < 0)
    goto errno_cleanup;
  tmpfile_exists = 1;
  k5_buf_init_dynamic_zap(&buf);
  marshal_header(context, &buf, princ);
  for (i = 0; creds[i] != ((void *)0); i++)
    k5_marshal_cred(&buf, version, creds[i]);
  ret = k5_buf_status(&buf);
  if (ret)
    goto cleanup;
  nwritten = write(fd, buf.data, buf.len);
  if (nwritten == -1)
    goto errno_cleanup;
  if ((size_t)nwritten != buf.len) {
    ret = (-1765328191L);
    goto cleanup;
  }
  st = close(fd);
  fd = -1;
  if (st != 0)
    goto errno_cleanup;
  st = rename(tmpname, data->filename);
  if (st != 0)
    goto errno_cleanup;
  tmpfile_exists = 0;
  cleanup:
  k5_buf_free(&buf);
  if (fd != -1)
    close(fd);
  if (tmpfile_exists)
    unlink(tmpname);
  free(tmpname);
  return ret;
  errno_cleanup:
  ret = interpret_errno(context, (*__errno_location()));
  goto cleanup;
}

c_fn static krb5_error_code interpret_errno(krb5_context context, int errnum) {
  krb5_error_code ret;
  switch (errnum) {
  case 2:
  case 20:
  case 40:
  case 36:
    ret = (-1765328189L);
  break;
  case 1:
  case 13:
  case 21:
  case 30:
    ret = (-1765328190L);
  break;
  case 22:
  case 17:
  case 14:
  case 9:
  case 11:
    ret = (-1765328188L);
  break;
  default:
    ret = (-1765328191L);
  break;
  }
  return ret;
}

c_global const krb5_cc_ops krb5_fcc_ops = {
  0, "FILE", fcc_get_name, fcc_resolve, fcc_generate_new, fcc_initialize, fcc_destroy, fcc_close,
  fcc_store, fcc_retrieve, fcc_get_principal, fcc_start_seq_get, fcc_next_cred, fcc_end_seq_get, fcc_remove_cred, fcc_set_flags,
  fcc_get_flags, fcc_ptcursor_new, fcc_ptcursor_next, fcc_ptcursor_free, fcc_replace, ((void *)0), fcc_lock, fcc_unlock,
  ((void *)0)
};

c_fn krb5_error_code krb5_change_cache(void) {
  return 0;
}

c_fn unsigned int krb5_get_notification_message(void) {
  return 0;
}

c_global const krb5_cc_ops krb5_cc_file_ops = {
  0, "FILE", fcc_get_name, fcc_resolve, fcc_generate_new, fcc_initialize, fcc_destroy, fcc_close,
  fcc_store, fcc_retrieve, fcc_get_principal, fcc_start_seq_get, fcc_next_cred, fcc_end_seq_get, fcc_remove_cred, fcc_set_flags,
  fcc_get_flags, fcc_ptcursor_new, fcc_ptcursor_next, fcc_ptcursor_free, fcc_replace, ((void *)0), fcc_lock, fcc_unlock,
  ((void *)0)
};

c_tu_end sourceTU

end Krb5.LibKrb5Ccache.CcFile
