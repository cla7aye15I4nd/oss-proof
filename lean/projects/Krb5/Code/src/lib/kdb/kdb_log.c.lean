import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibKdb.KdbLog

open C99

c_tu_begin sourceTU "src/lib/kdb/kdb_log.c"


c_typedef unsigned int __u_int;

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

c_typedef long __suseconds_t;

c_typedef long __blksize_t;

c_typedef long __blkcnt_t;

c_typedef long __ssize_t;

c_typedef long __syscall_slong_t;

c_typedef char * __caddr_t;

c_typedef unsigned int __socklen_t;

c_typedef __time_t time_t;

c_struct timespec {
  __time_t tv_sec;
  __syscall_slong_t tv_nsec;
};

c_typedef __off_t off_t;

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

c_pp "extern int stat(const char *restrict, struct stat *restrict) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern int stat(const char * __file, struct stat * __buf);

c_typedef __u_int u_int;

c_typedef __ssize_t ssize_t;

c_typedef __caddr_t caddr_t;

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

c_typedef __socklen_t socklen_t;

c_pp "extern __off_t lseek(int, __off_t, int) __attribute__((nothrow));"
c_proto extern __off_t lseek(int __fd, __off_t __offset, int __whence);

c_proto extern int close(int __fd);

c_proto extern ssize_t write(int __fd, const void * __buf, size_t __n);

c_enum {
  _SC_ARG_MAX,
  _SC_CHILD_MAX,
  _SC_CLK_TCK,
  _SC_NGROUPS_MAX,
  _SC_OPEN_MAX,
  _SC_STREAM_MAX,
  _SC_TZNAME_MAX,
  _SC_JOB_CONTROL,
  _SC_SAVED_IDS,
  _SC_REALTIME_SIGNALS,
  _SC_PRIORITY_SCHEDULING,
  _SC_TIMERS,
  _SC_ASYNCHRONOUS_IO,
  _SC_PRIORITIZED_IO,
  _SC_SYNCHRONIZED_IO,
  _SC_FSYNC,
  _SC_MAPPED_FILES,
  _SC_MEMLOCK,
  _SC_MEMLOCK_RANGE,
  _SC_MEMORY_PROTECTION,
  _SC_MESSAGE_PASSING,
  _SC_SEMAPHORES,
  _SC_SHARED_MEMORY_OBJECTS,
  _SC_AIO_LISTIO_MAX,
  _SC_AIO_MAX,
  _SC_AIO_PRIO_DELTA_MAX,
  _SC_DELAYTIMER_MAX,
  _SC_MQ_OPEN_MAX,
  _SC_MQ_PRIO_MAX,
  _SC_VERSION,
  _SC_PAGESIZE,
  _SC_RTSIG_MAX,
  _SC_SEM_NSEMS_MAX,
  _SC_SEM_VALUE_MAX,
  _SC_SIGQUEUE_MAX,
  _SC_TIMER_MAX,
  _SC_BC_BASE_MAX,
  _SC_BC_DIM_MAX,
  _SC_BC_SCALE_MAX,
  _SC_BC_STRING_MAX,
  _SC_COLL_WEIGHTS_MAX,
  _SC_EQUIV_CLASS_MAX,
  _SC_EXPR_NEST_MAX,
  _SC_LINE_MAX,
  _SC_RE_DUP_MAX,
  _SC_CHARCLASS_NAME_MAX,
  _SC_2_VERSION,
  _SC_2_C_BIND,
  _SC_2_C_DEV,
  _SC_2_FORT_DEV,
  _SC_2_FORT_RUN,
  _SC_2_SW_DEV,
  _SC_2_LOCALEDEF,
  _SC_PII,
  _SC_PII_XTI,
  _SC_PII_SOCKET,
  _SC_PII_INTERNET,
  _SC_PII_OSI,
  _SC_POLL,
  _SC_SELECT,
  _SC_UIO_MAXIOV,
  _SC_IOV_MAX = 60,
  _SC_PII_INTERNET_STREAM,
  _SC_PII_INTERNET_DGRAM,
  _SC_PII_OSI_COTS,
  _SC_PII_OSI_CLTS,
  _SC_PII_OSI_M,
  _SC_T_IOV_MAX,
  _SC_THREADS,
  _SC_THREAD_SAFE_FUNCTIONS,
  _SC_GETGR_R_SIZE_MAX,
  _SC_GETPW_R_SIZE_MAX,
  _SC_LOGIN_NAME_MAX,
  _SC_TTY_NAME_MAX,
  _SC_THREAD_DESTRUCTOR_ITERATIONS,
  _SC_THREAD_KEYS_MAX,
  _SC_THREAD_STACK_MIN,
  _SC_THREAD_THREADS_MAX,
  _SC_THREAD_ATTR_STACKADDR,
  _SC_THREAD_ATTR_STACKSIZE,
  _SC_THREAD_PRIORITY_SCHEDULING,
  _SC_THREAD_PRIO_INHERIT,
  _SC_THREAD_PRIO_PROTECT,
  _SC_THREAD_PROCESS_SHARED,
  _SC_NPROCESSORS_CONF,
  _SC_NPROCESSORS_ONLN,
  _SC_PHYS_PAGES,
  _SC_AVPHYS_PAGES,
  _SC_ATEXIT_MAX,
  _SC_PASS_MAX,
  _SC_XOPEN_VERSION,
  _SC_XOPEN_XCU_VERSION,
  _SC_XOPEN_UNIX,
  _SC_XOPEN_CRYPT,
  _SC_XOPEN_ENH_I18N,
  _SC_XOPEN_SHM,
  _SC_2_CHAR_TERM,
  _SC_2_C_VERSION,
  _SC_2_UPE,
  _SC_XOPEN_XPG2,
  _SC_XOPEN_XPG3,
  _SC_XOPEN_XPG4,
  _SC_CHAR_BIT,
  _SC_CHAR_MAX,
  _SC_CHAR_MIN,
  _SC_INT_MAX,
  _SC_INT_MIN,
  _SC_LONG_BIT,
  _SC_WORD_BIT,
  _SC_MB_LEN_MAX,
  _SC_NZERO,
  _SC_SSIZE_MAX,
  _SC_SCHAR_MAX,
  _SC_SCHAR_MIN,
  _SC_SHRT_MAX,
  _SC_SHRT_MIN,
  _SC_UCHAR_MAX,
  _SC_UINT_MAX,
  _SC_ULONG_MAX,
  _SC_USHRT_MAX,
  _SC_NL_ARGMAX,
  _SC_NL_LANGMAX,
  _SC_NL_MSGMAX,
  _SC_NL_NMAX,
  _SC_NL_SETMAX,
  _SC_NL_TEXTMAX,
  _SC_XBS5_ILP32_OFF32,
  _SC_XBS5_ILP32_OFFBIG,
  _SC_XBS5_LP64_OFF64,
  _SC_XBS5_LPBIG_OFFBIG,
  _SC_XOPEN_LEGACY,
  _SC_XOPEN_REALTIME,
  _SC_XOPEN_REALTIME_THREADS,
  _SC_ADVISORY_INFO,
  _SC_BARRIERS,
  _SC_BASE,
  _SC_C_LANG_SUPPORT,
  _SC_C_LANG_SUPPORT_R,
  _SC_CLOCK_SELECTION,
  _SC_CPUTIME,
  _SC_THREAD_CPUTIME,
  _SC_DEVICE_IO,
  _SC_DEVICE_SPECIFIC,
  _SC_DEVICE_SPECIFIC_R,
  _SC_FD_MGMT,
  _SC_FIFO,
  _SC_PIPE,
  _SC_FILE_ATTRIBUTES,
  _SC_FILE_LOCKING,
  _SC_FILE_SYSTEM,
  _SC_MONOTONIC_CLOCK,
  _SC_MULTI_PROCESS,
  _SC_SINGLE_PROCESS,
  _SC_NETWORKING,
  _SC_READER_WRITER_LOCKS,
  _SC_SPIN_LOCKS,
  _SC_REGEXP,
  _SC_REGEX_VERSION,
  _SC_SHELL,
  _SC_SIGNALS,
  _SC_SPAWN,
  _SC_SPORADIC_SERVER,
  _SC_THREAD_SPORADIC_SERVER,
  _SC_SYSTEM_DATABASE,
  _SC_SYSTEM_DATABASE_R,
  _SC_TIMEOUTS,
  _SC_TYPED_MEMORY_OBJECTS,
  _SC_USER_GROUPS,
  _SC_USER_GROUPS_R,
  _SC_2_PBS,
  _SC_2_PBS_ACCOUNTING,
  _SC_2_PBS_LOCATE,
  _SC_2_PBS_MESSAGE,
  _SC_2_PBS_TRACK,
  _SC_SYMLOOP_MAX,
  _SC_STREAMS,
  _SC_2_PBS_CHECKPOINT,
  _SC_V6_ILP32_OFF32,
  _SC_V6_ILP32_OFFBIG,
  _SC_V6_LP64_OFF64,
  _SC_V6_LPBIG_OFFBIG,
  _SC_HOST_NAME_MAX,
  _SC_TRACE,
  _SC_TRACE_EVENT_FILTER,
  _SC_TRACE_INHERIT,
  _SC_TRACE_LOG,
  _SC_LEVEL1_ICACHE_SIZE,
  _SC_LEVEL1_ICACHE_ASSOC,
  _SC_LEVEL1_ICACHE_LINESIZE,
  _SC_LEVEL1_DCACHE_SIZE,
  _SC_LEVEL1_DCACHE_ASSOC,
  _SC_LEVEL1_DCACHE_LINESIZE,
  _SC_LEVEL2_CACHE_SIZE,
  _SC_LEVEL2_CACHE_ASSOC,
  _SC_LEVEL2_CACHE_LINESIZE,
  _SC_LEVEL3_CACHE_SIZE,
  _SC_LEVEL3_CACHE_ASSOC,
  _SC_LEVEL3_CACHE_LINESIZE,
  _SC_LEVEL4_CACHE_SIZE,
  _SC_LEVEL4_CACHE_ASSOC,
  _SC_LEVEL4_CACHE_LINESIZE,
  _SC_IPV6 = 235,
  _SC_RAW_SOCKETS,
  _SC_V7_ILP32_OFF32,
  _SC_V7_ILP32_OFFBIG,
  _SC_V7_LP64_OFF64,
  _SC_V7_LPBIG_OFFBIG,
  _SC_SS_REPL_MAX,
  _SC_TRACE_EVENT_NAME_MAX,
  _SC_TRACE_NAME_MAX,
  _SC_TRACE_SYS_MAX,
  _SC_TRACE_USER_EVENT_MAX,
  _SC_XOPEN_STREAMS,
  _SC_THREAD_ROBUST_PRIO_INHERIT,
  _SC_THREAD_ROBUST_PRIO_PROTECT,
  _SC_MINSIGSTKSZ,
  _SC_SIGSTKSZ
};

c_pp "extern long sysconf(int) __attribute__((nothrow));"
c_proto extern long sysconf(int __name);

c_pp "extern int open(const char *, int, ...) __attribute__((nonnull(1)));"
c_proto extern int open(const char * __file, int __oflag, ...);

c_pp "extern void * mmap(void *, size_t, int, int, int, __off_t) __attribute__((nothrow));"
c_proto extern void * mmap(void * __addr, size_t __len, int __prot, int __flags, int __fd, __off_t __offset);

c_pp "extern int munmap(void *, size_t) __attribute__((nothrow));"
c_proto extern int munmap(void * __addr, size_t __len);

c_proto extern int msync(void * __addr, size_t __len, int __flags);

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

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

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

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
  ((void)(sizeof(((r == 0) ? 1 : 0))), __c_stmt_expr({ if (r == 0) { } else __assert_fail("r == 0", "../../include/k5-thread.h", 376, __PRETTY_FUNCTION__); }));
}

c_fn static inline void k5_mutex_unlock(k5_mutex_t * m) {
  int r = k5_os_mutex_unlock(m);
  if (r != 0) {
    fprintf(stderr, "k5_mutex_unlock: Received error %d (%s)\x0a", r, strerror(r));
  }
  ((void)(sizeof(((r == 0) ? 1 : 0))), __c_stmt_expr({ if (r == 0) { } else __assert_fail("r == 0", "../../include/k5-thread.h", 388, __PRETTY_FUNCTION__); }));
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

c_typedef unsigned int krb5_msgtype;

c_typedef unsigned int krb5_kvno;

c_typedef krb5_int32 krb5_addrtype;

c_typedef krb5_int32 krb5_enctype;

c_typedef krb5_int32 krb5_authdatatype;

c_typedef krb5_int32 krb5_preauthtype;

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

c_struct _krb5_enc_data {
  krb5_magic magic;
  krb5_enctype enctype;
  krb5_kvno kvno;
  krb5_data ciphertext;
};

c_typedef struct _krb5_enc_data krb5_enc_data;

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

c_struct _krb5_transited {
  krb5_magic magic;
  krb5_octet tr_type;
  krb5_data tr_contents;
};

c_typedef struct _krb5_transited krb5_transited;

c_struct _krb5_enc_tkt_part {
  krb5_magic magic;
  krb5_flags flags;
  krb5_keyblock * session;
  krb5_principal client;
  krb5_transited transited;
  krb5_ticket_times times;
  krb5_address * * caddrs;
  krb5_authdata * * authorization_data;
};

c_typedef struct _krb5_enc_tkt_part krb5_enc_tkt_part;

c_struct _krb5_ticket {
  krb5_magic magic;
  krb5_principal server;
  krb5_enc_data enc_part;
  krb5_enc_tkt_part * enc_part2;
};

c_typedef struct _krb5_ticket krb5_ticket;

c_struct _krb5_pa_data {
  krb5_magic magic;
  krb5_preauthtype pa_type;
  unsigned int length;
  krb5_octet * contents;
};

c_typedef struct _krb5_pa_data krb5_pa_data;

c_struct _krb5_kdc_req {
  krb5_magic magic;
  krb5_msgtype msg_type;
  krb5_pa_data * * padata;
  krb5_flags kdc_options;
  krb5_principal client;
  krb5_principal server;
  krb5_timestamp from;
  krb5_timestamp till;
  krb5_timestamp rtime;
  krb5_int32 nonce;
  int nktypes;
  krb5_enctype * ktype;
  krb5_address * * addresses;
  krb5_enc_data authorization_data;
  krb5_authdata * * unenc_authdata;
  krb5_ticket * * second_ticket;
};

c_typedef struct _krb5_kdc_req krb5_kdc_req;

c_proto krb5_error_code krb5_parse_name(krb5_context context, const char * name, krb5_principal * principal_out);

c_proto void krb5_free_principal(krb5_context context, krb5_principal val);

c_typedef krb5_int32 krb5_prompt_type;

c_fwd struct krb5_pac_data;

c_typedef struct krb5_pac_data * krb5_pac;

c_struct _krb5_trace_info {
  const char * message;
};

c_typedef struct _krb5_trace_info krb5_trace_info;

c_typedef void (*krb5_trace_callback)(krb5_context, const krb5_trace_info *, void *);

c_typedef krb5_error_code (*krb5_pre_send_fn)(krb5_context, void *, const krb5_data *, const krb5_data *, krb5_data * *, krb5_data * *);

c_typedef krb5_error_code (*krb5_post_recv_fn)(krb5_context, void *, krb5_error_code, const krb5_data *, const krb5_data *, const krb5_data *, krb5_data * *);

c_typedef struct _profile_t * profile_t;

c_struct iovec {
  void * iov_base;
  size_t iov_len;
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

c_proto extern int connect(int __fd, const struct sockaddr * __addr, socklen_t __len);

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

c_pp "extern int gettimeofday(struct timeval *restrict, void *restrict) __attribute__((nothrow, nonnull(1)));"
c_proto extern int gettimeofday(struct timeval * __tv, void * __tz);

c_typedef struct iovec sg_buf;

c_fn static inline int socket_connect(int fd, const struct sockaddr * addr, socklen_t addrlen) {
  int st;
  st = connect(fd, addr, addrlen);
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

c_proto krb5_error_code krb5_lock_file(krb5_context arg0, int arg1, int arg2);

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

c_proto extern void syslog(int __pri, const char * __fmt, ...);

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

c_struct _osa_policy_ent_t {
  int version;
  char * name;
  krb5_ui_4 pw_min_life;
  krb5_ui_4 pw_max_life;
  krb5_ui_4 pw_min_length;
  krb5_ui_4 pw_min_classes;
  krb5_ui_4 pw_history_num;
  krb5_ui_4 policy_refcnt;
  krb5_ui_4 pw_max_fail;
  krb5_ui_4 pw_failcnt_interval;
  krb5_ui_4 pw_lockout_duration;
  krb5_ui_4 attributes;
  krb5_ui_4 max_life;
  krb5_ui_4 max_renewable_life;
  char * allowed_keysalts;
  krb5_int16 n_tl_data;
  krb5_tl_data * tl_data;
};

c_typedef struct _osa_policy_ent_t * osa_policy_ent_t;

c_typedef void (*osa_adb_iter_policy_func)(void *, osa_policy_ent_t);

c_struct __krb5_key_salt_tuple {
  krb5_enctype ks_enctype;
  krb5_int32 ks_salttype;
};

c_typedef struct __krb5_key_salt_tuple krb5_key_salt_tuple;

c_struct _krb5_keylist_node {
  krb5_keyblock keyblock;
  krb5_kvno kvno;
  struct _krb5_keylist_node * next;
};

c_typedef struct _krb5_keylist_node krb5_keylist_node;

c_proto krb5_error_code krb5_db_open(krb5_context kcontext, char * * db_args, int mode);

c_proto void krb5_db_free_principal(krb5_context kcontext, krb5_db_entry * entry);

c_typedef int (*c2lean_fp_1)(krb5_pointer, krb5_db_entry *);

c_struct _kdb_vftabl {
  short maj_ver;
  short min_ver;
  krb5_error_code (*init_library)(void);
  krb5_error_code (*fini_library)(void);
  krb5_error_code (*init_module)(krb5_context, char *, char * *, int);
  krb5_error_code (*fini_module)(krb5_context);
  krb5_error_code (*create)(krb5_context, char *, char * *);
  krb5_error_code (*destroy)(krb5_context, char *, char * *);
  krb5_error_code (*get_age)(krb5_context, char *, time_t *);
  krb5_error_code (*lock)(krb5_context, int);
  krb5_error_code (*unlock)(krb5_context);
  krb5_error_code (*get_principal)(krb5_context, krb5_const_principal, unsigned int, krb5_db_entry * *);
  krb5_error_code (*put_principal)(krb5_context, krb5_db_entry *, char * *);
  krb5_error_code (*delete_principal)(krb5_context, krb5_const_principal);
  krb5_error_code (*rename_principal)(krb5_context, krb5_const_principal, krb5_const_principal);
  krb5_error_code (*iterate)(krb5_context, char *, c2lean_fp_1, krb5_pointer, krb5_flags);
  krb5_error_code (*create_policy)(krb5_context, osa_policy_ent_t);
  krb5_error_code (*get_policy)(krb5_context, char *, osa_policy_ent_t *);
  krb5_error_code (*put_policy)(krb5_context, osa_policy_ent_t);
  krb5_error_code (*iter_policy)(krb5_context, char *, osa_adb_iter_policy_func, void *);
  krb5_error_code (*delete_policy)(krb5_context, char *);
  krb5_error_code (*fetch_master_key)(krb5_context, krb5_principal, krb5_keyblock *, krb5_kvno *, char *);
  krb5_error_code (*fetch_master_key_list)(krb5_context, krb5_principal, const krb5_keyblock *, krb5_keylist_node * *);
  krb5_error_code (*store_master_key_list)(krb5_context, char *, krb5_principal, krb5_keylist_node *, char *);
  krb5_error_code (*dbe_search_enctype)(krb5_context, krb5_db_entry *, krb5_int32 *, krb5_int32, krb5_int32, krb5_int32, krb5_key_data * *);
  krb5_error_code (*change_pwd)(krb5_context, krb5_keyblock *, krb5_key_salt_tuple *, int, char *, int, unsigned int, krb5_db_entry *);
  krb5_error_code (*promote_db)(krb5_context, char *, char * *);
  krb5_error_code (*decrypt_key_data)(krb5_context, const krb5_keyblock *, const krb5_key_data *, krb5_keyblock *, krb5_keysalt *);
  krb5_error_code (*encrypt_key_data)(krb5_context, const krb5_keyblock *, const krb5_keyblock *, const krb5_keysalt *, int, krb5_key_data *);
  krb5_error_code (*check_transited_realms)(krb5_context, const krb5_data *, const krb5_data *, const krb5_data *);
  krb5_error_code (*check_policy_as)(krb5_context, krb5_kdc_req *, krb5_db_entry *, krb5_db_entry *, krb5_timestamp, const char * *, krb5_pa_data * * *);
  krb5_error_code (*check_policy_tgs)(krb5_context, krb5_kdc_req *, krb5_db_entry *, krb5_ticket *, const char * *, krb5_pa_data * * *);
  void (*audit_as_req)(krb5_context, krb5_kdc_req *, const krb5_address *, const krb5_address *, krb5_db_entry *, krb5_db_entry *, krb5_timestamp, krb5_error_code);
  void (*refresh_config)(krb5_context);
  krb5_error_code (*check_allowed_to_delegate)(krb5_context, krb5_const_principal, const krb5_db_entry *, krb5_const_principal);
  void (*free_principal_e_data)(krb5_context, krb5_octet *);
  krb5_error_code (*get_s4u_x509_principal)(krb5_context, const krb5_data *, krb5_const_principal, unsigned int, krb5_db_entry * *);
  krb5_error_code (*allowed_to_delegate_from)(krb5_context, krb5_const_principal, krb5_const_principal, krb5_pac, const krb5_db_entry *);
  krb5_error_code (*issue_pac)(krb5_context, unsigned int, krb5_db_entry *, krb5_keyblock *, krb5_db_entry *, krb5_db_entry *, krb5_timestamp, krb5_pac, krb5_pac, krb5_data * * *);
};

c_typedef struct _kdb_vftabl kdb_vftabl;

c_struct _db_library {
  char name[128];
  int reference_cnt;
  struct plugin_dir_handle dl_dir_handle;
  kdb_vftabl vftabl;
  struct _db_library * next;
  struct _db_library * prev;
};

c_typedef struct _db_library * db_library;

c_struct _kdb5_dal_handle {
  void * db_context;
  db_library lib_handle;
  krb5_keylist_node * master_keylist;
  krb5_principal master_princ;
};

c_enum iprop_role { IPROP_NULL = 0, IPROP_PRIMARY = 1, IPROP_REPLICA = 2 };

c_typedef enum iprop_role iprop_role;

c_typedef int32_t rpc_inline_t;

c_typedef int bool_t;

c_enum xdr_op { XDR_ENCODE = 0, XDR_DECODE = 1, XDR_FREE = 2 };

c_fwd struct xdr_ops;

c_fwd struct XDR;

c_struct xdr_ops {
  bool_t (*x_getlong)(struct XDR *, long *);
  bool_t (*x_putlong)(struct XDR *, long *);
  bool_t (*x_getbytes)(struct XDR *, caddr_t, u_int);
  bool_t (*x_putbytes)(struct XDR *, caddr_t, u_int);
  u_int (*x_getpostn)(struct XDR *);
  bool_t (*x_setpostn)(struct XDR *, u_int);
  rpc_inline_t * (*x_inline)(struct XDR *, int);
  void (*x_destroy)(struct XDR *);
};

c_struct XDR {
  enum xdr_op x_op;
  struct xdr_ops * x_ops;
  caddr_t x_public;
  void * x_private;
  caddr_t x_base;
  int x_handy;
};

c_typedef struct XDR XDR;

c_typedef bool_t (*xdrproc_t)(XDR *, void *);

c_proto extern unsigned long gssrpc_xdr_sizeof(xdrproc_t arg0, void * arg1);

c_proto extern void gssrpc_xdrmem_create(XDR * arg0, caddr_t arg1, u_int arg2, enum xdr_op arg3);

c_typedef struct {
  u_int utf8str_t_len;
  char * utf8str_t_val;
} utf8str_t;

c_typedef uint32_t kdb_sno_t;

c_struct kdbe_time_t {
  uint32_t seconds;
  uint32_t useconds;
};

c_typedef struct kdbe_time_t kdbe_time_t;

c_struct kdbe_key_t {
  int32_t k_ver;
  int32_t k_kvno;
  struct {
    u_int k_enctype_len;
    int32_t * k_enctype_val;
  } k_enctype;
  struct {
    u_int k_contents_len;
    utf8str_t * k_contents_val;
  } k_contents;
};

c_typedef struct kdbe_key_t kdbe_key_t;

c_struct kdbe_data_t {
  int32_t k_magic;
  utf8str_t k_data;
};

c_typedef struct kdbe_data_t kdbe_data_t;

c_struct kdbe_princ_t {
  utf8str_t k_realm;
  struct {
    u_int k_components_len;
    kdbe_data_t * k_components_val;
  } k_components;
  int32_t k_nametype;
};

c_typedef struct kdbe_princ_t kdbe_princ_t;

c_struct kdbe_tl_t {
  int16_t tl_type;
  struct {
    u_int tl_data_len;
    char * tl_data_val;
  } tl_data;
};

c_typedef struct kdbe_tl_t kdbe_tl_t;

c_typedef struct {
  u_int kdbe_pw_hist_t_len;
  kdbe_key_t * kdbe_pw_hist_t_val;
} kdbe_pw_hist_t;

c_enum kdbe_attr_type_t {
  AT_ATTRFLAGS = 0,
  AT_MAX_LIFE = 1,
  AT_MAX_RENEW_LIFE = 2,
  AT_EXP = 3,
  AT_PW_EXP = 4,
  AT_LAST_SUCCESS = 5,
  AT_LAST_FAILED = 6,
  AT_FAIL_AUTH_COUNT = 7,
  AT_PRINC = 8,
  AT_KEYDATA = 9,
  AT_TL_DATA = 10,
  AT_LEN = 11,
  AT_MOD_PRINC = 12,
  AT_MOD_TIME = 13,
  AT_MOD_WHERE = 14,
  AT_PW_LAST_CHANGE = 15,
  AT_PW_POLICY = 16,
  AT_PW_POLICY_SWITCH = 17,
  AT_PW_HIST_KVNO = 18,
  AT_PW_HIST = 19
};

c_typedef enum kdbe_attr_type_t kdbe_attr_type_t;

c_struct kdbe_val_t {
  kdbe_attr_type_t av_type;
  union {
    uint32_t av_attrflags;
    uint32_t av_max_life;
    uint32_t av_max_renew_life;
    uint32_t av_exp;
    uint32_t av_pw_exp;
    uint32_t av_last_success;
    uint32_t av_last_failed;
    uint32_t av_fail_auth_count;
    kdbe_princ_t av_princ;
    struct {
      u_int av_keydata_len;
      kdbe_key_t * av_keydata_val;
    } av_keydata;
    struct {
      u_int av_tldata_len;
      kdbe_tl_t * av_tldata_val;
    } av_tldata;
    int16_t av_len;
    uint32_t av_pw_last_change;
    kdbe_princ_t av_mod_princ;
    uint32_t av_mod_time;
    utf8str_t av_mod_where;
    utf8str_t av_pw_policy;
    bool_t av_pw_policy_switch;
    uint32_t av_pw_hist_kvno;
    struct {
      u_int av_pw_hist_len;
      kdbe_pw_hist_t * av_pw_hist_val;
    } av_pw_hist;
    struct {
      u_int av_extension_len;
      char * av_extension_val;
    } av_extension;
  } kdbe_val_t_u;
};

c_typedef struct kdbe_val_t kdbe_val_t;

c_typedef struct {
  u_int kdbe_t_len;
  kdbe_val_t * kdbe_t_val;
} kdbe_t;

c_struct kdb_incr_update_t {
  utf8str_t kdb_princ_name;
  kdb_sno_t kdb_entry_sno;
  kdbe_time_t kdb_time;
  kdbe_t kdb_update;
  bool_t kdb_deleted;
  bool_t kdb_commit;
  struct {
    u_int kdb_kdcs_seen_by_len;
    utf8str_t * kdb_kdcs_seen_by_val;
  } kdb_kdcs_seen_by;
  struct {
    u_int kdb_futures_len;
    char * kdb_futures_val;
  } kdb_futures;
};

c_typedef struct kdb_incr_update_t kdb_incr_update_t;

c_typedef struct {
  u_int kdb_ulog_t_len;
  kdb_incr_update_t * kdb_ulog_t_val;
} kdb_ulog_t;

c_enum update_status_t {
  UPDATE_OK = 0,
  UPDATE_ERROR = 1,
  UPDATE_FULL_RESYNC_NEEDED = 2,
  UPDATE_BUSY = 3,
  UPDATE_NIL = 4,
  UPDATE_PERM_DENIED = 5
};

c_typedef enum update_status_t update_status_t;

c_struct kdb_last_t {
  kdb_sno_t last_sno;
  kdbe_time_t last_time;
};

c_typedef struct kdb_last_t kdb_last_t;

c_struct kdb_incr_result_t {
  kdb_last_t lastentry;
  kdb_ulog_t updates;
  update_status_t ret;
};

c_typedef struct kdb_incr_result_t kdb_incr_result_t;

c_proto extern bool_t xdr_kdb_incr_update_t(XDR * arg0, kdb_incr_update_t * arg1);

c_proto krb5_error_code ulog_map(krb5_context context, const char * logname, uint32_t entries);

c_proto krb5_error_code ulog_init_header(krb5_context context);

c_proto krb5_error_code ulog_add_update(krb5_context context, kdb_incr_update_t * upd);

c_proto krb5_error_code ulog_get_entries(krb5_context context, const kdb_last_t * last, kdb_incr_result_t * ulog_handle);

c_proto krb5_error_code ulog_replay(krb5_context context, kdb_incr_result_t * incr_ret, char * * db_args);

c_proto krb5_error_code ulog_conv_2dbentry(krb5_context context, krb5_db_entry * * entry, kdb_incr_update_t * update);

c_proto void ulog_free_entries(kdb_incr_update_t * updates, int no_of_updates);

c_proto krb5_error_code ulog_set_role(krb5_context ctx, iprop_role role);

c_proto update_status_t ulog_get_sno_status(krb5_context context, const kdb_last_t * last);

c_proto krb5_error_code ulog_get_last(krb5_context context, kdb_last_t * last_out);

c_proto krb5_error_code ulog_set_last(krb5_context context, const kdb_last_t * last);

c_proto void ulog_fini(krb5_context context);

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

c_typedef struct _kdb_log_context kdb_log_context;

c_fn static inline uint8_t * ulog_record_ptr(kdb_hlog_t * ulog, size_t i, size_t bsize) {
  return (uint8_t *)ulog + (sizeof((*ulog))) + i * bsize;
}

c_fn static inline kdb_ent_header_t * ulog_index(kdb_hlog_t * ulog, size_t i) {
  return (void *)ulog_record_ptr(ulog, i, ulog->kdb_block);
}

c_proto krb5_error_code krb5int_put_principal_no_log(krb5_context kcontext, krb5_db_entry * entries);

c_proto krb5_error_code krb5int_delete_principal_no_log(krb5_context kcontext, krb5_principal search_for);

c_global static int pagesize = 0;

c_fn static kdb_log_context * create_log_context(krb5_context context) {
  kdb_log_context * log_ctx;
  if (context->kdblog_context != ((void *)0))
    return context->kdblog_context;
  log_ctx = calloc(1, (sizeof((*log_ctx))));
  if (log_ctx == ((void *)0))
    return ((void *)0);
  log_ctx->ulogfd = -1;
  context->kdblog_context = log_ctx;
  return log_ctx;
}

c_fn static inline krb5_boolean time_equal(const kdbe_time_t * a, const kdbe_time_t * b) {
  return a->seconds == b->seconds && a->useconds == b->useconds;
}

c_fn static void time_current(kdbe_time_t * out) {
  struct timeval timestamp;
  (void)gettimeofday(&timestamp, ((void *)0));
  out->seconds = timestamp.tv_sec;
  out->useconds = timestamp.tv_usec;
}

c_fn static void sync_update(kdb_hlog_t * ulog, kdb_ent_header_t * upd) {
  unsigned long start;
  unsigned long end;
  unsigned long size;
  if (!pagesize)
    pagesize = sysconf(_SC_PAGESIZE);
  start = (unsigned long)upd & ~(pagesize - 1);
  end = ((unsigned long)upd + ulog->kdb_block + (pagesize - 1)) & ~(pagesize - 1);
  size = end - start;
  if (msync((caddr_t)start, size, 4)) {
    syslog(3, dcgettext("mit-krb5", "could not sync ulog update to disk", 5));
    abort();
  }
}

c_fn static void sync_header(kdb_hlog_t * ulog) {
  if (!pagesize)
    pagesize = sysconf(_SC_PAGESIZE);
  if (msync((caddr_t)ulog, pagesize, 4)) {
    syslog(3, dcgettext("mit-krb5", "could not sync ulog header to disk", 5));
    abort();
  }
}

c_fn static void sync_ulog(kdb_hlog_t * ulog, uint32_t ulogentries) {
  size_t len;
  if (!pagesize)
    pagesize = sysconf(_SC_PAGESIZE);
  len = ((sizeof(kdb_hlog_t)) + ulogentries * ulog->kdb_block + (pagesize - 1)) & ~(pagesize - 1);
  if (msync(ulog, len, 4)) {
    syslog(3, dcgettext("mit-krb5", "could not sync the whole ulog to disk", 5));
    abort();
  }
}

c_fn static krb5_boolean check_sno(kdb_log_context * log_ctx, kdb_sno_t sno, const kdbe_time_t * timestamp) {
  unsigned int indx = (sno - 1) % log_ctx->ulogentries;
  kdb_ent_header_t * ent = ulog_index(log_ctx->ulog, indx);
  return ent->kdb_entry_sno == sno && time_equal(&ent->kdb_time, timestamp);
}

c_fn static update_status_t get_sno_status(kdb_log_context * log_ctx, const kdb_last_t * last) {
  kdb_hlog_t * ulog = log_ctx->ulog;
  if (last->last_sno == ulog->kdb_last_sno && time_equal(&last->last_time, &ulog->kdb_last_time))
    return UPDATE_NIL;
  if (ulog->kdb_num == 0 || last->last_sno > ulog->kdb_last_sno || last->last_sno < ulog->kdb_first_sno)
    return UPDATE_FULL_RESYNC_NEEDED;
  if (!check_sno(log_ctx, last->last_sno, &last->last_time))
    return UPDATE_FULL_RESYNC_NEEDED;
  return UPDATE_OK;
}

c_fn static krb5_error_code extend_file_to(int fd, unsigned int new_size) {
  off_t current_offset;
  static const char zero[512];
  ssize_t wrote_size;
  size_t write_size;
  current_offset = lseek(fd, 0, 2);
  if (current_offset < 0)
    return (*__errno_location());
  if (new_size > 2147483647)
    return 22;
  while (current_offset < (off_t)new_size) {
    write_size = new_size - current_offset;
    if (write_size > 512)
      write_size = 512;
    wrote_size = write(fd, zero, write_size);
    if (wrote_size < 0)
      return (*__errno_location());
    if (wrote_size == 0)
      return 22;
    current_offset += wrote_size;
    write_size = new_size - current_offset;
  }
  return 0;
}

c_fn static krb5_error_code resize(kdb_hlog_t * ulog, uint32_t ulogentries, int ulogfd, unsigned int recsize, const kdb_incr_update_t * upd) {
  size_t old_block = ulog->kdb_block;
  size_t new_block;
  size_t new_size;
  krb5_error_code retval;
  uint8_t * old_ent;
  uint8_t * new_ent;
  uint32_t i;
  if (ulog == ((void *)0))
    return (-1780008406L);
  new_size = (sizeof(kdb_hlog_t));
  new_block = (recsize / 2048) + 1;
  new_block *= 2048;
  new_size += ulogentries * new_block;
  if (new_block > (65535)) {
    syslog(3, dcgettext("mit-krb5", "ulog overflow caused by principal %.*s", 5), upd->kdb_princ_name.utf8str_t_len, upd->kdb_princ_name.utf8str_t_val);
    return (-1780008406L);
  }
  if (new_size > 268435456)
    return (-1780008406L);
  retval = extend_file_to(ulogfd, new_size);
  if (retval)
    return retval;
  for (i = ulogentries; i > 0; i.-) {
    old_ent = ulog_record_ptr(ulog, i - 1, old_block);
    new_ent = ulog_record_ptr(ulog, i - 1, new_block);
    memmove(new_ent, old_ent, old_block);
    memset(new_ent + old_block, 0, new_block - old_block);
  }
  syslog(6, dcgettext("mit-krb5", "ulog block size has been resized from %lu to %lu", 5), (unsigned long)old_block, (unsigned long)new_block);
  ulog->kdb_block = new_block;
  sync_ulog(ulog, ulogentries);
  return 0;
}

c_fn static void set_dummy(kdb_log_context * log_ctx, kdb_sno_t sno, const kdbe_time_t * kdb_time) {
  kdb_hlog_t * ulog = log_ctx->ulog;
  kdb_ent_header_t * ent = ulog_index(ulog, (sno - 1) % log_ctx->ulogentries);
  memset(ent, 0, (sizeof((*ent))));
  ent->kdb_umagic = 107352594;
  ent->kdb_entry_sno = sno;
  ent->kdb_time = *kdb_time;
  sync_update(ulog, ent);
  ulog->kdb_num = 1;
  ulog->kdb_first_sno = ulog->kdb_last_sno = sno;
  ulog->kdb_first_time = ulog->kdb_last_time = *kdb_time;
}

c_fn static void reset_ulog(kdb_log_context * log_ctx) {
  kdbe_time_t kdb_time;
  kdb_hlog_t * ulog = log_ctx->ulog;
  memset(ulog, 0, (sizeof((*ulog))));
  ulog->kdb_hmagic = 107356963;
  ulog->db_version_num = 1;
  ulog->kdb_block = 2048;
  time_current(&kdb_time);
  set_dummy(log_ctx, 1, &kdb_time);
  ulog->kdb_state = 1;
  sync_header(ulog);
}

c_fn static krb5_error_code lock_ulog(krb5_context context, int mode) {
  kdb_log_context * log_ctx = ((void *)0);
  kdb_hlog_t * ulog = ((void *)0);
  log_ctx = context->kdblog_context;
  ((void)(sizeof(((log_ctx != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (log_ctx != ((void *)0)) { } else __assert_fail("log_ctx != NULL", "kdb_log.c", 294, __PRETTY_FUNCTION__); }));
  ulog = log_ctx->ulog;
  ((void)(sizeof(((ulog != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (ulog != ((void *)0)) { } else __assert_fail("ulog != NULL", "kdb_log.c", 294, __PRETTY_FUNCTION__); }));
  return krb5_lock_file(context, log_ctx->ulogfd, mode);
}

c_fn static void unlock_ulog(krb5_context context) {
  (void)lock_ulog(context, 8);
}

c_fn static krb5_error_code store_update(kdb_log_context * log_ctx, kdb_incr_update_t * upd) {
  XDR xdrs;
  kdb_ent_header_t * indx_log;
  unsigned int i;
  unsigned int recsize;
  unsigned long upd_size;
  krb5_error_code retval;
  kdb_hlog_t * ulog = log_ctx->ulog;
  uint32_t ulogentries = log_ctx->ulogentries;
  upd_size = gssrpc_xdr_sizeof((xdrproc_t)xdr_kdb_incr_update_t, upd);
  recsize = (sizeof(kdb_ent_header_t)) + upd_size;
  if (recsize > ulog->kdb_block) {
    retval = resize(ulog, ulogentries, log_ctx->ulogfd, recsize, upd);
    if (retval)
      return retval;
  }
  ulog->kdb_state = 2;
  i = (upd->kdb_entry_sno - 1) % ulogentries;
  indx_log = ulog_index(ulog, i);
  memset(indx_log, 0, ulog->kdb_block);
  indx_log->kdb_umagic = 107352594;
  indx_log->kdb_entry_size = upd_size;
  indx_log->kdb_entry_sno = upd->kdb_entry_sno;
  indx_log->kdb_time = upd->kdb_time;
  indx_log->kdb_commit = 0;
  gssrpc_xdrmem_create(&xdrs, (char *)indx_log->entry_data, indx_log->kdb_entry_size, XDR_ENCODE);
  if (!xdr_kdb_incr_update_t(&xdrs, upd))
    return (-1780008409L);
  indx_log->kdb_commit = 1;
  sync_update(ulog, indx_log);
  ulog->kdb_last_sno = upd->kdb_entry_sno;
  ulog->kdb_last_time = upd->kdb_time;
  if (ulog->kdb_num == 0) {
    ulog->kdb_num = 1;
    ulog->kdb_first_sno = upd->kdb_entry_sno;
    ulog->kdb_first_time = upd->kdb_time;
  } else
    if (ulog->kdb_num < ulogentries) {
      ulog->kdb_num++;
    } else {
      i = upd->kdb_entry_sno % ulogentries;
      indx_log = ulog_index(ulog, i);
      ulog->kdb_first_sno = indx_log->kdb_entry_sno;
      ulog->kdb_first_time = indx_log->kdb_time;
    }
  ulog->kdb_state = 1;
  sync_header(ulog);
  return 0;
}

c_fn krb5_error_code ulog_add_update(krb5_context context, kdb_incr_update_t * upd) {
  krb5_error_code ret;
  kdb_log_context * log_ctx;
  kdb_hlog_t * ulog;
  log_ctx = context->kdblog_context;
  ((void)(sizeof(((log_ctx != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (log_ctx != ((void *)0)) { } else __assert_fail("log_ctx != NULL", "kdb_log.c", 382, __PRETTY_FUNCTION__); }));
  ulog = log_ctx->ulog;
  ((void)(sizeof(((ulog != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (ulog != ((void *)0)) { } else __assert_fail("ulog != NULL", "kdb_log.c", 382, __PRETTY_FUNCTION__); }));
  ret = lock_ulog(context, 2);
  if (ret)
    return ret;
  if (ulog->kdb_last_sno == (kdb_sno_t)-1)
    reset_ulog(log_ctx);
  upd->kdb_entry_sno = ulog->kdb_last_sno + 1;
  time_current(&upd->kdb_time);
  ret = store_update(log_ctx, upd);
  unlock_ulog(context);
  return ret;
}

c_fn krb5_error_code ulog_replay(krb5_context context, kdb_incr_result_t * incr_ret, char * * db_args) {
  krb5_db_entry * entry = ((void *)0);
  kdb_incr_update_t * upd = ((void *)0);
  kdb_incr_update_t * fupd;
  int i;
  int no_of_updates;
  krb5_error_code retval;
  krb5_principal dbprinc;
  char * dbprincstr;
  kdb_log_context * log_ctx;
  kdb_hlog_t * ulog = ((void *)0);
  log_ctx = context->kdblog_context;
  ((void)(sizeof(((log_ctx != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (log_ctx != ((void *)0)) { } else __assert_fail("log_ctx != NULL", "kdb_log.c", 412, __PRETTY_FUNCTION__); }));
  ulog = log_ctx->ulog;
  ((void)(sizeof(((ulog != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (ulog != ((void *)0)) { } else __assert_fail("ulog != NULL", "kdb_log.c", 412, __PRETTY_FUNCTION__); }));
  retval = krb5_db_open(context, db_args, 0 | 512);
  if (retval)
    return retval;
  no_of_updates = incr_ret->updates.kdb_ulog_t_len;
  upd = incr_ret->updates.kdb_ulog_t_val;
  fupd = upd;
  for (i = 0; i < no_of_updates; i++) {
    if (!upd->kdb_commit)
      continue;
    if (upd->kdb_deleted) {
      dbprincstr = k5memdup0(upd->kdb_princ_name.utf8str_t_val, upd->kdb_princ_name.utf8str_t_len, &retval);
      if (dbprincstr == ((void *)0))
        goto cleanup;
      retval = krb5_parse_name(context, dbprincstr, &dbprinc);
      free(dbprincstr);
      if (retval)
        goto cleanup;
      retval = krb5int_delete_principal_no_log(context, dbprinc);
      krb5_free_principal(context, dbprinc);
      if (retval == (-1780008443L))
        retval = 0;
      if (retval)
        goto cleanup;
    } else {
      retval = ulog_conv_2dbentry(context, &entry, upd);
      if (retval)
        goto cleanup;
      retval = krb5int_put_principal_no_log(context, entry);
      krb5_db_free_principal(context, entry);
      if (retval)
        goto cleanup;
    }
    retval = lock_ulog(context, 2);
    if (retval)
      goto cleanup;
    if (ulog->kdb_num != 0 && upd->kdb_entry_sno != ulog->kdb_last_sno + 1)
      reset_ulog(log_ctx);
    retval = store_update(log_ctx, upd);
    unlock_ulog(context);
    if (retval)
      goto cleanup;
    upd++;
  }
  cleanup:
  if (retval)
    (void)ulog_init_header(context);
  if (fupd)
    ulog_free_entries(fupd, no_of_updates);
  return retval;
}

c_fn krb5_error_code ulog_init_header(krb5_context context) {
  krb5_error_code ret;
  kdb_log_context * log_ctx;
  kdb_hlog_t * ulog;
  log_ctx = context->kdblog_context;
  ((void)(sizeof(((log_ctx != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (log_ctx != ((void *)0)) { } else __assert_fail("log_ctx != NULL", "kdb_log.c", 490, __PRETTY_FUNCTION__); }));
  ulog = log_ctx->ulog;
  ((void)(sizeof(((ulog != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (ulog != ((void *)0)) { } else __assert_fail("ulog != NULL", "kdb_log.c", 490, __PRETTY_FUNCTION__); }));
  ret = lock_ulog(context, 2);
  if (ret)
    return ret;
  reset_ulog(log_ctx);
  unlock_ulog(context);
  return 0;
}

c_fn krb5_error_code ulog_map(krb5_context context, const char * logname, uint32_t ulogentries) {
  struct stat st;
  krb5_error_code retval;
  uint32_t filesize;
  kdb_log_context * log_ctx;
  kdb_hlog_t * ulog = ((void *)0);
  krb5_boolean locked = 0;
  log_ctx = create_log_context(context);
  if (log_ctx == ((void *)0))
    return 12;
  if (stat(logname, &st) == -1) {
    log_ctx->ulogfd = open(logname, 2 | 64, 384);
    if (log_ctx->ulogfd == -1) {
      retval = (*__errno_location());
      goto cleanup;
    }
    filesize = (sizeof(kdb_hlog_t)) + ulogentries * 2048;
    retval = extend_file_to(log_ctx->ulogfd, filesize);
    if (retval)
      goto cleanup;
  } else {
    log_ctx->ulogfd = open(logname, 2, 384);
    if (log_ctx->ulogfd == -1) {
      retval = (*__errno_location());
      goto cleanup;
    }
  }
  ulog = mmap(0, 268435456, 1 | 2, 1, log_ctx->ulogfd, 0);
  if (ulog == ((void *)-1)) {
    retval = (*__errno_location());
    goto cleanup;
  }
  log_ctx->ulog = ulog;
  log_ctx->ulogentries = ulogentries;
  retval = lock_ulog(context, 2);
  if (retval)
    goto cleanup;
  locked = 1;
  if (ulog->kdb_hmagic != 107356963) {
    if (ulog->kdb_hmagic != 0) {
      retval = (-1780008407L);
      goto cleanup;
    }
    reset_ulog(log_ctx);
  }
  if (ulog->kdb_num != 0 && (ulog->kdb_num > ulogentries || !check_sno(log_ctx, ulog->kdb_first_sno, &ulog->kdb_first_time) || !check_sno(log_ctx, ulog->kdb_last_sno, &ulog->kdb_last_time)))
    reset_ulog(log_ctx);
  if (ulog->kdb_num != ulogentries) {
    filesize = (sizeof(kdb_hlog_t)) + ulogentries * ulog->kdb_block;
    retval = extend_file_to(log_ctx->ulogfd, filesize);
    if (retval)
      goto cleanup;
  }
  cleanup:
  if (locked)
    unlock_ulog(context);
  if (retval)
    ulog_fini(context);
  return retval;
}

c_fn krb5_error_code ulog_get_entries(krb5_context context, const kdb_last_t * last, kdb_incr_result_t * ulog_handle) {
  XDR xdrs;
  kdb_ent_header_t * indx_log;
  kdb_incr_update_t * upd;
  unsigned int indx;
  unsigned int count;
  uint32_t sno;
  krb5_error_code retval;
  kdb_log_context * log_ctx;
  kdb_hlog_t * ulog = ((void *)0);
  uint32_t ulogentries;
  log_ctx = context->kdblog_context;
  ((void)(sizeof(((log_ctx != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (log_ctx != ((void *)0)) { } else __assert_fail("log_ctx != NULL", "kdb_log.c", 594, __PRETTY_FUNCTION__); }));
  ulog = log_ctx->ulog;
  ((void)(sizeof(((ulog != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (ulog != ((void *)0)) { } else __assert_fail("ulog != NULL", "kdb_log.c", 594, __PRETTY_FUNCTION__); }));
  ulogentries = log_ctx->ulogentries;
  retval = lock_ulog(context, 1);
  if (retval)
    return retval;
  if (ulog->kdb_state != 1)
    reset_ulog(log_ctx);
  ulog_handle->ret = get_sno_status(log_ctx, last);
  if (ulog_handle->ret != UPDATE_OK)
    goto cleanup;
  sno = last->last_sno;
  count = ulog->kdb_last_sno - sno;
  upd = calloc(count, (sizeof(kdb_incr_update_t)));
  if (upd == ((void *)0)) {
    ulog_handle->ret = UPDATE_ERROR;
    retval = 12;
    goto cleanup;
  }
  ulog_handle->updates.kdb_ulog_t_val = upd;
  for (; sno < ulog->kdb_last_sno; sno++) {
    indx = sno % ulogentries;
    indx_log = ulog_index(ulog, indx);
    memset(upd, 0, (sizeof(kdb_incr_update_t)));
    gssrpc_xdrmem_create(&xdrs, (char *)indx_log->entry_data, indx_log->kdb_entry_size, XDR_DECODE);
    if (!xdr_kdb_incr_update_t(&xdrs, upd)) {
      ulog_handle->ret = UPDATE_ERROR;
      retval = (-1780008409L);
      goto cleanup;
    }
    upd->kdb_commit = indx_log->kdb_commit;
    upd++;
  }
  ulog_handle->updates.kdb_ulog_t_len = count;
  ulog_handle->lastentry.last_sno = ulog->kdb_last_sno;
  ulog_handle->lastentry.last_time.seconds = ulog->kdb_last_time.seconds;
  ulog_handle->lastentry.last_time.useconds = ulog->kdb_last_time.useconds;
  ulog_handle->ret = UPDATE_OK;
  cleanup:
  unlock_ulog(context);
  return retval;
}

c_fn krb5_error_code ulog_set_role(krb5_context ctx, iprop_role role) {
  if (create_log_context(ctx) == ((void *)0))
    return 12;
  ctx->kdblog_context->iproprole = role;
  return 0;
}

c_fn update_status_t ulog_get_sno_status(krb5_context context, const kdb_last_t * last) {
  update_status_t status;
  if (lock_ulog(context, 1) != 0)
    return UPDATE_ERROR;
  status = get_sno_status(context->kdblog_context, last);
  unlock_ulog(context);
  return status;
}

c_fn krb5_error_code ulog_get_last(krb5_context context, kdb_last_t * last_out) {
  krb5_error_code ret;
  kdb_log_context * log_ctx;
  kdb_hlog_t * ulog;
  log_ctx = context->kdblog_context;
  ((void)(sizeof(((log_ctx != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (log_ctx != ((void *)0)) { } else __assert_fail("log_ctx != NULL", "kdb_log.c", 679, __PRETTY_FUNCTION__); }));
  ulog = log_ctx->ulog;
  ((void)(sizeof(((ulog != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (ulog != ((void *)0)) { } else __assert_fail("ulog != NULL", "kdb_log.c", 679, __PRETTY_FUNCTION__); }));
  ret = lock_ulog(context, 1);
  if (ret)
    return ret;
  last_out->last_sno = log_ctx->ulog->kdb_last_sno;
  last_out->last_time = log_ctx->ulog->kdb_last_time;
  unlock_ulog(context);
  return 0;
}

c_fn krb5_error_code ulog_set_last(krb5_context context, const kdb_last_t * last) {
  krb5_error_code ret;
  kdb_log_context * log_ctx;
  kdb_hlog_t * ulog;
  log_ctx = context->kdblog_context;
  ((void)(sizeof(((log_ctx != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (log_ctx != ((void *)0)) { } else __assert_fail("log_ctx != NULL", "kdb_log.c", 696, __PRETTY_FUNCTION__); }));
  ulog = log_ctx->ulog;
  ((void)(sizeof(((ulog != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (ulog != ((void *)0)) { } else __assert_fail("ulog != NULL", "kdb_log.c", 696, __PRETTY_FUNCTION__); }));
  ret = lock_ulog(context, 2);
  if (ret)
    return ret;
  set_dummy(log_ctx, last->last_sno, &last->last_time);
  sync_header(ulog);
  unlock_ulog(context);
  return 0;
}

c_fn void ulog_fini(krb5_context context) {
  kdb_log_context * log_ctx = context->kdblog_context;
  if (log_ctx == ((void *)0))
    return;
  if (log_ctx->ulog != ((void *)0))
    munmap(log_ctx->ulog, 268435456);
  if (log_ctx->ulogfd != -1)
    close(log_ctx->ulogfd);
  free(log_ctx);
  context->kdblog_context = ((void *)0);
}

c_tu_end sourceTU

end Krb5.LibKdb.KdbLog
