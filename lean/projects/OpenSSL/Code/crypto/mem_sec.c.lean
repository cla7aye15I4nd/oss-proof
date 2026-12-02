import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Crypto.MemSec

open C99

c_tu_begin sourceTU "crypto/mem_sec.c"


c_typedef long __off_t;

c_typedef long __ssize_t;

c_typedef __ssize_t ssize_t;

c_typedef unsigned long size_t;

c_typedef ssize_t ossl_ssize_t;

c_typedef void CRYPTO_RWLOCK;

c_proto CRYPTO_RWLOCK * CRYPTO_THREAD_lock_new(void);

c_proto int CRYPTO_THREAD_read_lock(CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_THREAD_write_lock(CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_THREAD_unlock(CRYPTO_RWLOCK * lock);

c_proto void CRYPTO_THREAD_lock_free(CRYPTO_RWLOCK * lock);

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_calloc(size_t, size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_calloc(size_t num, size_t size, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_pp "void * CRYPTO_secure_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_secure_malloc(size_t num, const char * file, int line);

c_proto int CRYPTO_secure_allocated(const void * ptr);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_pp "void OPENSSL_die(const char *, const char *, int) __attribute__((noreturn));"
c_proto void OPENSSL_die(const char * assertion, const char * file, int line);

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

c_pp "extern long syscall(long, ...) __attribute__((nothrow));"
c_proto extern long syscall(long __sysno, ...);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern void * mmap(void *, size_t, int, int, int, __off_t) __attribute__((nothrow));"
c_proto extern void * mmap(void * __addr, size_t __len, int __prot, int __flags, int __fd, __off_t __offset);

c_pp "extern int munmap(void *, size_t) __attribute__((nothrow));"
c_proto extern int munmap(void * __addr, size_t __len);

c_pp "extern int mprotect(void *, size_t, int) __attribute__((nothrow));"
c_proto extern int mprotect(void * __addr, size_t __len, int __prot);

c_pp "extern int madvise(void *, size_t, int) __attribute__((nothrow));"
c_proto extern int madvise(void * __addr, size_t __len, int __advice);

c_pp "extern int mlock(const void *, size_t) __attribute__((nothrow));"
c_proto extern int mlock(const void * __addr, size_t __len);

c_global static size_t secure_mem_used;

c_global static int secure_mem_initialized;

c_global static CRYPTO_RWLOCK * sec_malloc_lock = ((void *)0);

c_proto static int sh_init(size_t size, size_t minsize);

c_proto static void * sh_malloc(size_t size);

c_proto static void sh_free(void * ptr);

c_proto static void sh_done(void);

c_proto static size_t sh_actual_size(char * ptr);

c_proto static int sh_allocated(const char * ptr);

c_fn int CRYPTO_secure_malloc_init(size_t size, size_t minsize) {
  int ret = 0;
  if (!secure_mem_initialized) {
    sec_malloc_lock = CRYPTO_THREAD_lock_new();
    if (sec_malloc_lock == ((void *)0))
      return 0;
    if ((ret = sh_init(size, minsize)) != 0) {
      secure_mem_initialized = 1;
    } else {
      CRYPTO_THREAD_lock_free(sec_malloc_lock);
      sec_malloc_lock = ((void *)0);
    }
  }
  return ret;
}

c_fn int CRYPTO_secure_malloc_done(void) {
  if (secure_mem_used == 0) {
    sh_done();
    secure_mem_initialized = 0;
    CRYPTO_THREAD_lock_free(sec_malloc_lock);
    sec_malloc_lock = ((void *)0);
    return 1;
  }
  return 0;
}

c_fn int CRYPTO_secure_malloc_initialized(void) {
  return secure_mem_initialized;
}

c_fn void * CRYPTO_secure_malloc(size_t num, const char * file, int line) {
  void * ret = ((void *)0);
  size_t actual_size;
  int reason = 111;
  if (!secure_mem_initialized) {
    return CRYPTO_malloc(num, file, line);
  }
  if (!CRYPTO_THREAD_write_lock(sec_malloc_lock)) {
    reason = (15 | (2 << 18L));
    goto err;
  }
  ret = sh_malloc(num);
  actual_size = ret ? sh_actual_size(ret) : 0;
  secure_mem_used += actual_size;
  CRYPTO_THREAD_unlock(sec_malloc_lock);
  err:
  if (ret == ((void *)0) && (file != ((void *)0) || line != 0)) {
    ERR_new();
    ERR_set_debug(file, line, ((void *)0));
    ERR_set_error(15, reason, ((void *)0));
  }
  return ret;
}

c_pp "void * CRYPTO_secure_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_fn void * CRYPTO_secure_zalloc(size_t num, const char * file, int line) {
  if (secure_mem_initialized)
    return CRYPTO_secure_malloc(num, file, line);
  return CRYPTO_zalloc(num, file, line);
}

c_fn void CRYPTO_secure_free(void * ptr, const char * file, int line) {
  size_t actual_size;
  if (ptr == ((void *)0))
    return;
  if (!CRYPTO_secure_allocated(ptr)) {
    CRYPTO_free(ptr, file, line);
    return;
  }
  if (!CRYPTO_THREAD_write_lock(sec_malloc_lock))
    return;
  actual_size = sh_actual_size(ptr);
  OPENSSL_cleanse(ptr, actual_size);
  secure_mem_used -= actual_size;
  sh_free(ptr);
  CRYPTO_THREAD_unlock(sec_malloc_lock);
}

c_fn void CRYPTO_secure_clear_free(void * ptr, size_t num, const char * file, int line) {
  size_t actual_size;
  if (ptr == ((void *)0))
    return;
  if (!CRYPTO_secure_allocated(ptr)) {
    OPENSSL_cleanse(ptr, num);
    CRYPTO_free(ptr, file, line);
    return;
  }
  if (!CRYPTO_THREAD_write_lock(sec_malloc_lock))
    return;
  actual_size = sh_actual_size(ptr);
  OPENSSL_cleanse(ptr, actual_size);
  secure_mem_used -= actual_size;
  sh_free(ptr);
  CRYPTO_THREAD_unlock(sec_malloc_lock);
}

c_fn int CRYPTO_secure_allocated(const void * ptr) {
  if (!secure_mem_initialized)
    return 0;
  return sh_allocated(ptr);
}

c_fn size_t CRYPTO_secure_used(void) {
  size_t ret = 0;
  if (!secure_mem_initialized)
    return 0;
  if (!CRYPTO_THREAD_read_lock(sec_malloc_lock))
    return 0;
  ret = secure_mem_used;
  CRYPTO_THREAD_unlock(sec_malloc_lock);
  return ret;
}

c_fn size_t CRYPTO_secure_actual_size(void * ptr) {
  size_t actual_size;
  if (!secure_mem_initialized)
    return 0;
  if (!CRYPTO_THREAD_read_lock(sec_malloc_lock))
    return 0;
  actual_size = sh_actual_size(ptr);
  CRYPTO_THREAD_unlock(sec_malloc_lock);
  return actual_size;
}

c_struct sh_list_st {
  struct sh_list_st * next;
  struct sh_list_st * * p_next;
};

c_typedef struct sh_list_st SH_LIST;

c_struct sh_st {
  char * map_result;
  size_t map_size;
  char * arena;
  size_t arena_size;
  char * * freelist;
  ossl_ssize_t freelist_size;
  size_t minsize;
  unsigned char * bittable;
  unsigned char * bitmalloc;
  size_t bittable_size;
};

c_typedef struct sh_st SH;

c_global static SH sh;

c_fn static size_t sh_getlist(char * ptr) {
  ossl_ssize_t list = sh.freelist_size - 1;
  size_t bit = (sh.arena_size + ptr - sh.arena) / sh.minsize;
  for (; bit; bit >>= 1, list.-) {
    if ((sh.bittable[(bit) >> 3] & (((size_t)1) << ((bit) & 7))))
      break;
    (void)(((bit & 1) == 0) ? 0 : (OPENSSL_die("assertion failed: (bit & 1) == 0", "crypto/mem_sec.c", 359), 1));
  }
  return list;
}

c_fn static int sh_testbit(char * ptr, int list, unsigned char * table) {
  size_t bit;
  (void)((list >= 0 && list < sh.freelist_size) ? 0 : (OPENSSL_die("assertion failed: list >= 0 && list < sh.freelist_size", "crypto/mem_sec.c", 369), 1));
  (void)((((ptr - sh.arena) & ((sh.arena_size >> list) - 1)) == 0) ? 0 : (OPENSSL_die("assertion failed: ((ptr - sh.arena) & ((sh.arena_size >> list) - 1)) == 0", "crypto/mem_sec.c", 370), 1));
  bit = (((size_t)1) << list) + ((ptr - sh.arena) / (sh.arena_size >> list));
  (void)((bit > 0 && bit < sh.bittable_size) ? 0 : (OPENSSL_die("assertion failed: bit > 0 && bit < sh.bittable_size", "crypto/mem_sec.c", 372), 1));
  return (table[(bit) >> 3] & (((size_t)1) << ((bit) & 7)));
}

c_fn static void sh_clearbit(char * ptr, int list, unsigned char * table) {
  size_t bit;
  (void)((list >= 0 && list < sh.freelist_size) ? 0 : (OPENSSL_die("assertion failed: list >= 0 && list < sh.freelist_size", "crypto/mem_sec.c", 380), 1));
  (void)((((ptr - sh.arena) & ((sh.arena_size >> list) - 1)) == 0) ? 0 : (OPENSSL_die("assertion failed: ((ptr - sh.arena) & ((sh.arena_size >> list) - 1)) == 0", "crypto/mem_sec.c", 381), 1));
  bit = (((size_t)1) << list) + ((ptr - sh.arena) / (sh.arena_size >> list));
  (void)((bit > 0 && bit < sh.bittable_size) ? 0 : (OPENSSL_die("assertion failed: bit > 0 && bit < sh.bittable_size", "crypto/mem_sec.c", 383), 1));
  (void)(((table[(bit) >> 3] & (((size_t)1) << ((bit) & 7)))) ? 0 : (OPENSSL_die("assertion failed: TESTBIT(table, bit)", "crypto/mem_sec.c", 384), 1));
  (table[(bit) >> 3] &= (255 & ~(((size_t)1) << ((bit) & 7))));
}

c_fn static void sh_setbit(char * ptr, int list, unsigned char * table) {
  size_t bit;
  (void)((list >= 0 && list < sh.freelist_size) ? 0 : (OPENSSL_die("assertion failed: list >= 0 && list < sh.freelist_size", "crypto/mem_sec.c", 392), 1));
  (void)((((ptr - sh.arena) & ((sh.arena_size >> list) - 1)) == 0) ? 0 : (OPENSSL_die("assertion failed: ((ptr - sh.arena) & ((sh.arena_size >> list) - 1)) == 0", "crypto/mem_sec.c", 393), 1));
  bit = (((size_t)1) << list) + ((ptr - sh.arena) / (sh.arena_size >> list));
  (void)((bit > 0 && bit < sh.bittable_size) ? 0 : (OPENSSL_die("assertion failed: bit > 0 && bit < sh.bittable_size", "crypto/mem_sec.c", 395), 1));
  (void)((!(table[(bit) >> 3] & (((size_t)1) << ((bit) & 7)))) ? 0 : (OPENSSL_die("assertion failed: !TESTBIT(table, bit)", "crypto/mem_sec.c", 396), 1));
  (table[(bit) >> 3] |= (((size_t)1) << ((bit) & 7)));
}

c_fn static void sh_add_to_list(char * * list, char * ptr) {
  SH_LIST * temp;
  (void)((((char *)(list) >= (char *)sh.freelist && (char *)(list) < (char *)&sh.freelist[sh.freelist_size])) ? 0 : (OPENSSL_die("assertion failed: WITHIN_FREELIST(list)", "crypto/mem_sec.c", 404), 1));
  (void)((((char *)(ptr) >= sh.arena && (char *)(ptr) < &sh.arena[sh.arena_size])) ? 0 : (OPENSSL_die("assertion failed: WITHIN_ARENA(ptr)", "crypto/mem_sec.c", 405), 1));
  temp = (SH_LIST *)ptr;
  temp->next = *(SH_LIST * *)list;
  (void)((temp->next == ((void *)0) || ((char *)(temp->next) >= sh.arena && (char *)(temp->next) < &sh.arena[sh.arena_size])) ? 0 : (OPENSSL_die("assertion failed: temp->next == NULL || WITHIN_ARENA(temp->next)", "crypto/mem_sec.c", 409), 1));
  temp->p_next = (SH_LIST * *)list;
  if (temp->next != ((void *)0)) {
    (void)(((char * *)temp->next->p_next == list) ? 0 : (OPENSSL_die("assertion failed: (char **)temp->next->p_next == list", "crypto/mem_sec.c", 413), 1));
    temp->next->p_next = &(temp->next);
  }
  *list = ptr;
}

c_fn static void sh_remove_from_list(char * ptr) {
  SH_LIST * temp;
  SH_LIST * temp2;
  temp = (SH_LIST *)ptr;
  if (temp->next != ((void *)0))
    temp->next->p_next = temp->p_next;
  *temp->p_next = temp->next;
  if (temp->next == ((void *)0))
    return;
  temp2 = temp->next;
  (void)((((char *)(temp2->p_next) >= (char *)sh.freelist && (char *)(temp2->p_next) < (char *)&sh.freelist[sh.freelist_size]) || ((char *)(temp2->p_next) >= sh.arena && (char *)(temp2->p_next) < &sh.arena[sh.arena_size])) ? 0 : (OPENSSL_die("assertion failed: WITHIN_FREELIST(temp2->p_next) || WITHIN_ARENA(temp2->p_next)", "crypto/mem_sec.c", 432), 1));
}

c_fn static int sh_init(size_t size, size_t minsize) {
  int ret;
  size_t i;
  size_t pgsize;
  size_t aligned;
  memset(&sh, 0, (sizeof((sh))));
  (void)((size > 0) ? 0 : (OPENSSL_die("assertion failed: size > 0", "crypto/mem_sec.c", 449), 1));
  (void)(((size & (size - 1)) == 0) ? 0 : (OPENSSL_die("assertion failed: (size & (size - 1)) == 0", "crypto/mem_sec.c", 450), 1));
  if (size == 0 || (size & (size - 1)) != 0)
    goto err;
  if (minsize <= (sizeof(SH_LIST))) {
    (void)(((sizeof(SH_LIST)) <= 65536) ? 0 : (OPENSSL_die("assertion failed: sizeof(SH_LIST) <= 65536", "crypto/mem_sec.c", 455), 1));
    minsize = (sizeof(SH_LIST)) - 1;
    minsize |= minsize >> 1;
    minsize |= minsize >> 2;
    if ((sizeof(SH_LIST)) > 16)
      minsize |= minsize >> 4;
    if ((sizeof(SH_LIST)) > 256)
      minsize |= minsize >> 8;
    minsize++;
  } else {
    (void)(((minsize & (minsize - 1)) == 0) ? 0 : (OPENSSL_die("assertion failed: (minsize & (minsize - 1)) == 0", "crypto/mem_sec.c", 471), 1));
    if ((minsize & (minsize - 1)) != 0)
      goto err;
  }
  sh.arena_size = size;
  sh.minsize = minsize;
  sh.bittable_size = (sh.arena_size / sh.minsize) * 2;
  if (sh.bittable_size >> 3 == 0)
    goto err;
  sh.freelist_size = -1;
  for (i = sh.bittable_size; i; i >>= 1)
    sh.freelist_size++;
  sh.freelist = CRYPTO_calloc(sh.freelist_size, (sizeof(char *)), "crypto/mem_sec.c", 488);
  (void)((sh.freelist != ((void *)0)) ? 0 : (OPENSSL_die("assertion failed: sh.freelist != NULL", "crypto/mem_sec.c", 489), 1));
  if (sh.freelist == ((void *)0))
    goto err;
  sh.bittable = CRYPTO_zalloc(sh.bittable_size >> 3, "crypto/mem_sec.c", 493);
  (void)((sh.bittable != ((void *)0)) ? 0 : (OPENSSL_die("assertion failed: sh.bittable != NULL", "crypto/mem_sec.c", 494), 1));
  if (sh.bittable == ((void *)0))
    goto err;
  sh.bitmalloc = CRYPTO_zalloc(sh.bittable_size >> 3, "crypto/mem_sec.c", 498);
  (void)((sh.bitmalloc != ((void *)0)) ? 0 : (OPENSSL_die("assertion failed: sh.bitmalloc != NULL", "crypto/mem_sec.c", 499), 1));
  if (sh.bitmalloc == ((void *)0))
    goto err;
  {
    long tmppgsize = sysconf(_SC_PAGESIZE);
    if (tmppgsize < 1)
      pgsize = 4096;
    else
      pgsize = (size_t)tmppgsize;
  }
  sh.map_size = pgsize + sh.arena_size + pgsize;
  sh.map_result = mmap(((void *)0), sh.map_size, 1 | 2, 32 | 2 | 0, -1, 0);
  if (sh.map_result == ((void *)-1))
    goto err;
  sh.arena = (char *)(sh.map_result + pgsize);
  sh_setbit(sh.arena, 0, sh.bittable);
  sh_add_to_list(&sh.freelist[0], sh.arena);
  ret = 1;
  if (mprotect(sh.map_result, pgsize, 0) < 0)
    ret = 2;
  aligned = (pgsize + sh.arena_size + (pgsize - 1)) & ~(pgsize - 1);
  if (mprotect(sh.map_result + aligned, pgsize, 0) < 0)
    ret = 2;
  if (syscall(325, sh.arena, sh.arena_size, 1) < 0) {
    if ((*__errno_location()) == 38) {
      if (mlock(sh.arena, sh.arena_size) < 0)
        ret = 2;
    } else {
      ret = 2;
    }
  }
  if (madvise(sh.arena, sh.arena_size, 16) < 0)
    ret = 2;
  return ret;
  err:
  sh_done();
  return 0;
}

c_fn static void sh_done(void) {
  CRYPTO_free(sh.freelist, "crypto/mem_sec.c", 605);
  CRYPTO_free(sh.bittable, "crypto/mem_sec.c", 606);
  CRYPTO_free(sh.bitmalloc, "crypto/mem_sec.c", 607);
  if (sh.map_result != ((void *)-1) && sh.map_size)
    munmap(sh.map_result, sh.map_size);
  memset(&sh, 0, (sizeof((sh))));
}

c_fn static int sh_allocated(const char * ptr) {
  return ((char *)(ptr) >= sh.arena && (char *)(ptr) < &sh.arena[sh.arena_size]) ? 1 : 0;
}

c_fn static char * sh_find_my_buddy(char * ptr, int list) {
  size_t bit;
  char * chunk = ((void *)0);
  bit = (((size_t)1) << list) + (ptr - sh.arena) / (sh.arena_size >> list);
  bit ^= 1;
  if ((sh.bittable[(bit) >> 3] & (((size_t)1) << ((bit) & 7))) && !(sh.bitmalloc[(bit) >> 3] & (((size_t)1) << ((bit) & 7))))
    chunk = sh.arena + ((bit & ((((size_t)1) << list) - 1)) * (sh.arena_size >> list));
  return chunk;
}

c_fn static void * sh_malloc(size_t size) {
  ossl_ssize_t list;
  ossl_ssize_t slist;
  size_t i;
  char * chunk;
  if (size > sh.arena_size)
    return ((void *)0);
  list = sh.freelist_size - 1;
  for (i = sh.minsize; i < size; i <<= 1)
    list.-;
  if (list < 0)
    return ((void *)0);
  for (slist = list; slist >= 0; slist.-)
    if (sh.freelist[slist] != ((void *)0))
      break;
  if (slist < 0)
    return ((void *)0);
  while (slist != list) {
    char * temp = sh.freelist[slist];
    (void)((!sh_testbit(temp, (int)slist, sh.bitmalloc)) ? 0 : (OPENSSL_die("assertion failed: !sh_testbit(temp, (int)slist, sh.bitmalloc)", "crypto/mem_sec.c", 664), 1));
    sh_clearbit(temp, (int)slist, sh.bittable);
    sh_remove_from_list(temp);
    (void)((temp != sh.freelist[slist]) ? 0 : (OPENSSL_die("assertion failed: temp != sh.freelist[slist]", "crypto/mem_sec.c", 667), 1));
    slist++;
    (void)((!sh_testbit(temp, (int)slist, sh.bitmalloc)) ? 0 : (OPENSSL_die("assertion failed: !sh_testbit(temp, (int)slist, sh.bitmalloc)", "crypto/mem_sec.c", 673), 1));
    sh_setbit(temp, (int)slist, sh.bittable);
    sh_add_to_list(&sh.freelist[slist], temp);
    (void)((sh.freelist[slist] == temp) ? 0 : (OPENSSL_die("assertion failed: sh.freelist[slist] == temp", "crypto/mem_sec.c", 676), 1));
    temp += sh.arena_size >> slist;
    (void)((!sh_testbit(temp, (int)slist, sh.bitmalloc)) ? 0 : (OPENSSL_die("assertion failed: !sh_testbit(temp, (int)slist, sh.bitmalloc)", "crypto/mem_sec.c", 680), 1));
    sh_setbit(temp, (int)slist, sh.bittable);
    sh_add_to_list(&sh.freelist[slist], temp);
    (void)((sh.freelist[slist] == temp) ? 0 : (OPENSSL_die("assertion failed: sh.freelist[slist] == temp", "crypto/mem_sec.c", 683), 1));
    (void)((temp - (sh.arena_size >> slist) == sh_find_my_buddy(temp, (int)slist)) ? 0 : (OPENSSL_die("assertion failed: temp - (sh.arena_size >> slist) == sh_find_my_buddy(temp, (int)slist)", "crypto/mem_sec.c", 685), 1));
  }
  chunk = sh.freelist[list];
  (void)((sh_testbit(chunk, (int)list, sh.bittable)) ? 0 : (OPENSSL_die("assertion failed: sh_testbit(chunk, (int)list, sh.bittable)", "crypto/mem_sec.c", 690), 1));
  sh_setbit(chunk, (int)list, sh.bitmalloc);
  sh_remove_from_list(chunk);
  (void)((((char *)(chunk) >= sh.arena && (char *)(chunk) < &sh.arena[sh.arena_size])) ? 0 : (OPENSSL_die("assertion failed: WITHIN_ARENA(chunk)", "crypto/mem_sec.c", 694), 1));
  memset(chunk, 0, (sizeof(SH_LIST)));
  return chunk;
}

c_fn static void sh_free(void * ptr) {
  size_t list;
  void * buddy;
  if (ptr == ((void *)0))
    return;
  (void)((((char *)(ptr) >= sh.arena && (char *)(ptr) < &sh.arena[sh.arena_size])) ? 0 : (OPENSSL_die("assertion failed: WITHIN_ARENA(ptr)", "crypto/mem_sec.c", 709), 1));
  if (!((char *)(ptr) >= sh.arena && (char *)(ptr) < &sh.arena[sh.arena_size]))
    return;
  list = sh_getlist(ptr);
  (void)((sh_testbit(ptr, (int)list, sh.bittable)) ? 0 : (OPENSSL_die("assertion failed: sh_testbit(ptr, (int)list, sh.bittable)", "crypto/mem_sec.c", 714), 1));
  sh_clearbit(ptr, (int)list, sh.bitmalloc);
  sh_add_to_list(&sh.freelist[list], ptr);
  while ((buddy = sh_find_my_buddy(ptr, (int)list)) != ((void *)0)) {
    (void)((ptr == sh_find_my_buddy(buddy, (int)list)) ? 0 : (OPENSSL_die("assertion failed: ptr == sh_find_my_buddy(buddy, (int)list)", "crypto/mem_sec.c", 720), 1));
    (void)((ptr != ((void *)0)) ? 0 : (OPENSSL_die("assertion failed: ptr != NULL", "crypto/mem_sec.c", 721), 1));
    (void)((!sh_testbit(ptr, (int)list, sh.bitmalloc)) ? 0 : (OPENSSL_die("assertion failed: !sh_testbit(ptr, (int)list, sh.bitmalloc)", "crypto/mem_sec.c", 722), 1));
    sh_clearbit(ptr, (int)list, sh.bittable);
    sh_remove_from_list(ptr);
    (void)((!sh_testbit(ptr, (int)list, sh.bitmalloc)) ? 0 : (OPENSSL_die("assertion failed: !sh_testbit(ptr, (int)list, sh.bitmalloc)", "crypto/mem_sec.c", 725), 1));
    sh_clearbit(buddy, (int)list, sh.bittable);
    sh_remove_from_list(buddy);
    list.-;
    memset(ptr > buddy ? ptr : buddy, 0, (sizeof(SH_LIST)));
    if (ptr > buddy)
      ptr = buddy;
    (void)((!sh_testbit(ptr, (int)list, sh.bitmalloc)) ? 0 : (OPENSSL_die("assertion failed: !sh_testbit(ptr, (int)list, sh.bitmalloc)", "crypto/mem_sec.c", 736), 1));
    sh_setbit(ptr, (int)list, sh.bittable);
    sh_add_to_list(&sh.freelist[list], ptr);
    (void)((sh.freelist[list] == ptr) ? 0 : (OPENSSL_die("assertion failed: sh.freelist[list] == ptr", "crypto/mem_sec.c", 739), 1));
  }
}

c_fn static size_t sh_actual_size(char * ptr) {
  int list;
  (void)((((char *)(ptr) >= sh.arena && (char *)(ptr) < &sh.arena[sh.arena_size])) ? 0 : (OPENSSL_die("assertion failed: WITHIN_ARENA(ptr)", "crypto/mem_sec.c", 747), 1));
  if (!((char *)(ptr) >= sh.arena && (char *)(ptr) < &sh.arena[sh.arena_size]))
    return 0;
  list = (int)sh_getlist(ptr);
  (void)((sh_testbit(ptr, list, sh.bittable)) ? 0 : (OPENSSL_die("assertion failed: sh_testbit(ptr, list, sh.bittable)", "crypto/mem_sec.c", 751), 1));
  return sh.arena_size / (((size_t)1) << list);
}

c_tu_end sourceTU

end OpenSSL.Crypto.MemSec
