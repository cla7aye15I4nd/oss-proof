import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.UtilSupport.Threads

open C99

c_tu_begin sourceTU "src/util/support/threads.c"


c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_proto extern _Bool __assert_single_arg(_Bool arg0);

c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern char * strerror(int) __attribute__((nothrow));"
c_proto extern char * strerror(int __errnum);

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_typedef long __ssize_t;

c_typedef unsigned int __socklen_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef __ssize_t ssize_t;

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

c_typedef unsigned long pthread_t;

c_typedef union {
  char __size[4];
  int __align;
} pthread_mutexattr_t;

c_typedef unsigned int pthread_key_t;

c_typedef int pthread_once_t;

c_union pthread_attr_t {
  char __size[56];
  long __align;
};

c_typedef union pthread_attr_t pthread_attr_t;

c_typedef union {
  struct __pthread_mutex_s __data;
  char __size[40];
  long __align;
} pthread_mutex_t;

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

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

c_typedef unsigned char k5_os_nothread_once_t;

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

c_pp "extern int pthread_create(pthread_t *restrict, const pthread_attr_t *restrict, void *(*)(void *), void *restrict) __attribute__((nothrow, nonnull(1, 3), weak));"
c_proto extern int pthread_create(pthread_t * __newthread, const pthread_attr_t * __attr, void * (*__start_routine)(void *), void * __arg);

c_pp "extern int pthread_join(pthread_t, void **) __attribute__((weak));"
c_proto extern int pthread_join(pthread_t __th, void * * __thread_return);

c_pp "extern pthread_t pthread_self(void) __attribute__((nothrow, const, weak));"
c_proto extern pthread_t pthread_self(void);

c_pp "extern int pthread_once(pthread_once_t *, void (*)(void)) __attribute__((nonnull(1, 2), weak));"
c_proto extern int pthread_once(pthread_once_t * __once_control, void (*__init_routine)(void));

c_pp "extern int pthread_mutex_init(pthread_mutex_t *, const pthread_mutexattr_t *) __attribute__((nothrow, nonnull(1), weak));"
c_proto extern int pthread_mutex_init(pthread_mutex_t * __mutex, const pthread_mutexattr_t * __mutexattr);

c_pp "extern int pthread_mutex_destroy(pthread_mutex_t *) __attribute__((nothrow, nonnull(1), weak));"
c_proto extern int pthread_mutex_destroy(pthread_mutex_t * __mutex);

c_pp "extern int pthread_mutex_lock(pthread_mutex_t *) __attribute__((nothrow, nonnull(1), weak));"
c_proto extern int pthread_mutex_lock(pthread_mutex_t * __mutex);

c_pp "extern int pthread_mutex_unlock(pthread_mutex_t *) __attribute__((nothrow, nonnull(1), weak));"
c_proto extern int pthread_mutex_unlock(pthread_mutex_t * __mutex);

c_pp "extern int pthread_key_create(pthread_key_t *, void (*)(void *)) __attribute__((nothrow, nonnull(1), weak));"
c_proto extern int pthread_key_create(pthread_key_t * __key, void (*__destr_function)(void *));

c_pp "extern int pthread_key_delete(pthread_key_t) __attribute__((nothrow, weak));"
c_proto extern int pthread_key_delete(pthread_key_t __key);

c_pp "extern void * pthread_getspecific(pthread_key_t) __attribute__((nothrow, weak));"
c_proto extern void * pthread_getspecific(pthread_key_t __key);

c_pp "extern int pthread_setspecific(pthread_key_t, const void *) __attribute__((nothrow, weak));"
c_proto extern int pthread_setspecific(pthread_key_t __key, const void * __pointer);

c_typedef struct {
  pthread_once_t o;
  k5_os_nothread_once_t n;
} k5_once_t;

c_proto int k5_once(k5_once_t * once, void (*fn)(void));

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
  ((void)(sizeof((__assert_single_arg(r == 0)))), __c_stmt_expr({ if (r == 0) { } else __assert_fail("r == 0", "../../include/k5-thread.h", 376, __PRETTY_FUNCTION__); }));
}

c_fn static inline void k5_mutex_unlock(k5_mutex_t * m) {
  int r = k5_os_mutex_unlock(m);
  if (r != 0) {
    fprintf(stderr, "k5_mutex_unlock: Received error %d (%s)\x0a", r, strerror(r));
  }
  ((void)(sizeof((__assert_single_arg(r == 0)))), __c_stmt_expr({ if (r == 0) { } else __assert_fail("r == 0", "../../include/k5-thread.h", 388, __PRETTY_FUNCTION__); }));
}

c_typedef enum { K5_KEY_COM_ERR, K5_KEY_GSS_KRB5_SET_CCACHE_OLD_NAME, K5_KEY_GSS_KRB5_CCACHE_NAME, K5_KEY_GSS_KRB5_ERROR_MESSAGE, K5_KEY_GSS_SPNEGO_STATUS, K5_KEY_MAX } k5_key_t;

c_proto extern int krb5int_key_register(k5_key_t arg0, void (*arg1)(void *));

c_proto extern void * krb5int_getspecific(k5_key_t arg0);

c_proto extern int krb5int_setspecific(k5_key_t arg0, void * arg1);

c_proto extern int krb5int_key_delete(k5_key_t arg0);

c_proto extern int krb5int_mutex_alloc(k5_mutex_t * * arg0);

c_proto extern void krb5int_mutex_free(k5_mutex_t * arg0);

c_proto extern void krb5int_mutex_lock(k5_mutex_t * arg0);

c_proto extern void krb5int_mutex_unlock(k5_mutex_t * arg0);

c_typedef struct {
  k5_once_t once;
  int error;
  int did_run;
  void (*fn)(void);
} k5_init_t;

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

c_proto extern int krb5int_call_thread_support_init(void);

c_proto extern int krb5int_err_init(void);

c_proto static int krb5int_thread_support_init(void);

c_proto static void krb5int_thread_support_init__aux(void);

c_global static k5_init_t krb5int_thread_support_init__once = { { 0, 2 }, 0, 0, krb5int_thread_support_init__aux };

c_fn static void krb5int_thread_support_init__aux(void) {
  krb5int_thread_support_init__once.did_run = 1;
  krb5int_thread_support_init__once.error = krb5int_thread_support_init();
}

c_proto static void krb5int_thread_support_fini(void);

c_proto int krb5int_pthread_loaded(void);

c_global static k5_mutex_t key_lock = { .__data = { 0, 0, 0, 0, PTHREAD_MUTEX_TIMED_NP, 0, 0, { ((void *)0), ((void *)0) } } };

c_typedef void (*c2lean_fp_1)(void *);

c_global static c2lean_fp_1 destructors[5];

c_global static unsigned char destructors_set[5];

c_struct tsd_block {
  struct tsd_block * next;
  void * values[5];
};

c_global static volatile int flag_pthread_loaded = -1;

c_fn static void loaded_test_aux(void) {
  if (flag_pthread_loaded == -1)
    flag_pthread_loaded = 1;
  else
    flag_pthread_loaded = 0;
}

c_global static pthread_once_t loaded_test_once = 0;

c_fn int krb5int_pthread_loaded(void) {
  int x = flag_pthread_loaded;
  if (x != -1)
    return x;
  if (&pthread_getspecific == 0 || &pthread_setspecific == 0 || &pthread_key_create == 0 || &pthread_key_delete == 0 || &pthread_once == 0 || &pthread_mutex_lock == 0 || &pthread_mutex_unlock == 0 || &pthread_mutex_destroy == 0 || &pthread_mutex_init == 0 || &pthread_self == 0 || &pthread_create == 0 || &pthread_join == 0 || pthread_once(&loaded_test_once, loaded_test_aux) != 0 || pthread_once(&loaded_test_once, loaded_test_aux) != 0 || flag_pthread_loaded < 0) {
    flag_pthread_loaded = 0;
    return 0;
  }
  return flag_pthread_loaded;
}

c_global static struct tsd_block tsd_if_single;

c_global static pthread_key_t key;

c_proto static void thread_termination(void * arg0);

c_fn static void thread_termination(void * tptr) {
  int i;
  int pass;
  int none_found;
  struct tsd_block * t = tptr;
  k5_mutex_lock(&key_lock);
  pass = 0;
  none_found = 0;
  while (pass < 4 && !none_found) {
    none_found = 1;
    for (i = 0; i < K5_KEY_MAX; i++) {
      if (destructors_set[i] && destructors[i] && t->values[i]) {
        void * v = t->values[i];
        t->values[i] = 0;
        (*destructors[i])(v);
        none_found = 0;
      }
    }
  }
  free(t);
  k5_mutex_unlock(&key_lock);
}

c_fn void * krb5int_getspecific(k5_key_t keynum) {
  struct tsd_block * t;
  int err;
  err = (__c_stmt_expr({ k5_init_t * k5int_i = (&krb5int_thread_support_init__once); int k5int_err = k5_once(&k5int_i->once, k5int_i->fn); (k5int_err ? k5int_err : (((void)(sizeof((__assert_single_arg(k5int_i->did_run != 0)))), __c_stmt_expr({ if (k5int_i->did_run != 0) { } else __assert_fail("k5int_i->did_run != 0", "threads.c", 234, __PRETTY_FUNCTION__); })), k5int_i->error)); }));
  if (err)
    return ((void *)0);
  ((void)(sizeof((__assert_single_arg(destructors_set[keynum] == 1)))), __c_stmt_expr({ if (destructors_set[keynum] == 1) { } else __assert_fail("destructors_set[keynum] == 1", "threads.c", 238, __PRETTY_FUNCTION__); }));
  if ((krb5int_pthread_loaded()))
    t = pthread_getspecific(key);
  else
    t = (&tsd_if_single);
  if (t == ((void *)0))
    return ((void *)0);
  return t->values[keynum];
}

c_fn int krb5int_setspecific(k5_key_t keynum, void * value) {
  struct tsd_block * t;
  int err;
  err = (__c_stmt_expr({ k5_init_t * k5int_i = (&krb5int_thread_support_init__once); int k5int_err = k5_once(&k5int_i->once, k5int_i->fn); (k5int_err ? k5int_err : (((void)(sizeof((__assert_single_arg(k5int_i->did_run != 0)))), __c_stmt_expr({ if (k5int_i->did_run != 0) { } else __assert_fail("k5int_i->did_run != 0", "threads.c", 267, __PRETTY_FUNCTION__); })), k5int_i->error)); }));
  if (err)
    return err;
  ((void)(sizeof((__assert_single_arg(destructors_set[keynum] == 1)))), __c_stmt_expr({ if (destructors_set[keynum] == 1) { } else __assert_fail("destructors_set[keynum] == 1", "threads.c", 271, __PRETTY_FUNCTION__); }));
  if ((krb5int_pthread_loaded())) {
    t = pthread_getspecific(key);
    if (t == ((void *)0)) {
      int i;
      t = malloc((sizeof((*t))));
      if (t == ((void *)0))
        return 12;
      for (i = 0; i < K5_KEY_MAX; i++)
        t->values[i] = 0;
      t->next = 0;
      err = pthread_setspecific(key, t);
      if (err) {
        free(t);
        return err;
      }
    }
  } else {
    t = (&tsd_if_single);
  }
  t->values[keynum] = value;
  return 0;
}

c_fn int krb5int_key_register(k5_key_t keynum, void (*destructor)(void *)) {
  int err;
  err = (__c_stmt_expr({ k5_init_t * k5int_i = (&krb5int_thread_support_init__once); int k5int_err = k5_once(&k5int_i->once, k5int_i->fn); (k5int_err ? k5int_err : (((void)(sizeof((__assert_single_arg(k5int_i->did_run != 0)))), __c_stmt_expr({ if (k5int_i->did_run != 0) { } else __assert_fail("k5int_i->did_run != 0", "threads.c", 329, __PRETTY_FUNCTION__); })), k5int_i->error)); }));
  if (err)
    return err;
  k5_mutex_lock(&key_lock);
  ((void)(sizeof((__assert_single_arg(destructors_set[keynum] == 0)))), __c_stmt_expr({ if (destructors_set[keynum] == 0) { } else __assert_fail("destructors_set[keynum] == 0", "threads.c", 351, __PRETTY_FUNCTION__); }));
  destructors_set[keynum] = 1;
  destructors[keynum] = destructor;
  k5_mutex_unlock(&key_lock);
  return 0;
}

c_fn int krb5int_key_delete(k5_key_t keynum) {
  k5_mutex_lock(&key_lock);
  ((void)(sizeof((__assert_single_arg(destructors_set[keynum] == 1)))), __c_stmt_expr({ if (destructors_set[keynum] == 1) { } else __assert_fail("destructors_set[keynum] == 1", "threads.c", 387, __PRETTY_FUNCTION__); }));
  destructors_set[keynum] = 0;
  destructors[keynum] = ((void *)0);
  k5_mutex_unlock(&key_lock);
  return 0;
}

c_fn int krb5int_call_thread_support_init(void) {
  return (__c_stmt_expr({ k5_init_t * k5int_i = (&krb5int_thread_support_init__once); int k5int_err = k5_once(&k5int_i->once, k5int_i->fn); (k5int_err ? k5int_err : (((void)(sizeof((__assert_single_arg(k5int_i->did_run != 0)))), __c_stmt_expr({ if (k5int_i->did_run != 0) { } else __assert_fail("k5int_i->did_run != 0", "threads.c", 399, __PRETTY_FUNCTION__); })), k5int_i->error)); }));
}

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

c_proto extern int krb5int_init_fac(void);

c_proto extern void krb5int_fini_fac(void);

c_fn static int krb5int_thread_support_init(void) {
  int err;
  err = k5_mutex_finish_init(&key_lock);
  if (err)
    return err;
  if ((krb5int_pthread_loaded())) {
    err = pthread_key_create(&key, thread_termination);
    if (err)
      return err;
  }
  err = krb5int_init_fac();
  if (err)
    return err;
  err = krb5int_err_init();
  if (err)
    return err;
  return 0;
}

c_pp "__attribute__((unused))"
c_fn static void krb5int_thread_support_fini(void) {
  if (!(krb5int_thread_support_init__once.did_run && krb5int_thread_support_init__once.error == 0))
    return;
  if (!(krb5int_thread_support_init__once.did_run && krb5int_thread_support_init__once.error == 0))
    return;
  if ((krb5int_pthread_loaded()))
    pthread_key_delete(key);
  (k5_os_mutex_destroy(&key_lock));
  krb5int_fini_fac();
}

c_fn int krb5int_mutex_alloc(k5_mutex_t * * m) {
  k5_mutex_t * ptr;
  int err;
  ptr = malloc((sizeof(k5_mutex_t)));
  if (ptr == ((void *)0))
    return 12;
  err = k5_mutex_init(ptr);
  if (err) {
    free(ptr);
    return err;
  }
  *m = ptr;
  return 0;
}

c_fn void krb5int_mutex_free(k5_mutex_t * m) {
  (void)(k5_os_mutex_destroy(m));
  free(m);
}

c_fn void krb5int_mutex_lock(k5_mutex_t * m) {
  k5_mutex_lock(m);
}

c_fn void krb5int_mutex_unlock(k5_mutex_t * m) {
  k5_mutex_unlock(m);
}

c_fn int k5_os_mutex_init(k5_os_mutex * m) {
  if (krb5int_pthread_loaded())
    return pthread_mutex_init(m, 0);
  else
    return 0;
}

c_fn int k5_os_mutex_destroy(k5_os_mutex * m) {
  if (krb5int_pthread_loaded())
    return pthread_mutex_destroy(m);
  else
    return 0;
}

c_fn int k5_os_mutex_lock(k5_os_mutex * m) {
  if (krb5int_pthread_loaded())
    return pthread_mutex_lock(m);
  else
    return 0;
}

c_fn int k5_os_mutex_unlock(k5_os_mutex * m) {
  if (krb5int_pthread_loaded())
    return pthread_mutex_unlock(m);
  else
    return 0;
}

c_fn int k5_once(k5_once_t * once, void (*fn)(void)) {
  if (krb5int_pthread_loaded())
    return pthread_once(&once->o, fn);
  else
    return (*(&once->n) == 3 ? 0 : *(&once->n) == 2 ? (*(&once->n) = 4, (fn)(), *(&once->n) = 3, 0) : (((void)(sizeof((__assert_single_arg(*(&once->n) != 4)))), __c_stmt_expr({ if (*(&once->n) != 4) { } else __assert_fail("*(&once->n) != 4", "threads.c", 562, __PRETTY_FUNCTION__); })), ((void)(sizeof((__assert_single_arg(*(&once->n) == 2 || *(&once->n) == 3)))), __c_stmt_expr({ if (*(&once->n) == 2 || *(&once->n) == 3) { } else __assert_fail("*(&once->n) == 2 || *(&once->n) == 3", "threads.c", 562, __PRETTY_FUNCTION__); })), 0));
}

c_tu_end sourceTU

end Krb5.UtilSupport.Threads
