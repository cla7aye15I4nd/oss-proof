import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibGlthread.Lock

open C99

c_tu_begin sourceTU "lib/glthread/lock.c"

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

c_struct __pthread_rwlock_arch_t {
  unsigned int __readers;
  unsigned int __writers;
  unsigned int __wrphase_futex;
  unsigned int __writers_futex;
  unsigned int __pad3;
  unsigned int __pad4;
  int __cur_writer;
  int __shared;
  unsigned long __pad1;
  unsigned long __pad2;
  unsigned int __flags;
};

c_typedef union {
  char __size[4];
  int __align;
} pthread_mutexattr_t;

c_typedef union {
  struct __pthread_mutex_s __data;
  char __size[40];
  long __align;
} pthread_mutex_t;

c_typedef union {
  struct __pthread_rwlock_arch_t __data;
  char __size[56];
  long __align;
} pthread_rwlock_t;

c_typedef union {
  char __size[8];
  long __align;
} pthread_rwlockattr_t;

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

c_enum { PTHREAD_RWLOCK_PREFER_READER_NP, PTHREAD_RWLOCK_PREFER_WRITER_NP, PTHREAD_RWLOCK_PREFER_WRITER_NONRECURSIVE_NP, PTHREAD_RWLOCK_DEFAULT_NP = 0 };

c_pp "extern int pthread_mutex_init(pthread_mutex_t *, const pthread_mutexattr_t *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int pthread_mutex_init(pthread_mutex_t * __mutex, const pthread_mutexattr_t * __mutexattr);

c_pp "extern int pthread_mutexattr_init(pthread_mutexattr_t *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int pthread_mutexattr_init(pthread_mutexattr_t * __attr);

c_pp "extern int pthread_mutexattr_destroy(pthread_mutexattr_t *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int pthread_mutexattr_destroy(pthread_mutexattr_t * __attr);

c_pp "extern int pthread_mutexattr_settype(pthread_mutexattr_t *, int) __attribute__((nothrow, nonnull(1)));"
c_proto extern int pthread_mutexattr_settype(pthread_mutexattr_t * __attr, int __kind);

c_pp "extern int pthread_rwlock_init(pthread_rwlock_t *restrict, const pthread_rwlockattr_t *restrict) __attribute__((nothrow, nonnull(1)));"
c_proto extern int pthread_rwlock_init(pthread_rwlock_t * __rwlock, const pthread_rwlockattr_t * __attr);

c_pp "extern int pthread_rwlockattr_init(pthread_rwlockattr_t *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int pthread_rwlockattr_init(pthread_rwlockattr_t * __attr);

c_pp "extern int pthread_rwlockattr_destroy(pthread_rwlockattr_t *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int pthread_rwlockattr_destroy(pthread_rwlockattr_t * __attr);

c_pp "extern int pthread_rwlockattr_setkind_np(pthread_rwlockattr_t *, int) __attribute__((nothrow, nonnull(1)));"
c_proto extern int pthread_rwlockattr_setkind_np(pthread_rwlockattr_t * __attr, int __pref);

c_proto extern int libunistring_glthread_rwlock_init_for_glibc(pthread_rwlock_t * lock);

c_typedef pthread_mutex_t gl_recursive_lock_t;

c_proto extern int libunistring_glthread_recursive_lock_init_multithreaded(gl_recursive_lock_t * lock);

c_fn int libunistring_glthread_rwlock_init_for_glibc(pthread_rwlock_t * lock) {
  pthread_rwlockattr_t attributes;
  int err = pthread_rwlockattr_init(&attributes);
  if (err != 0)
    return err;
  err = pthread_rwlockattr_setkind_np(&attributes, PTHREAD_RWLOCK_PREFER_WRITER_NONRECURSIVE_NP);
  if (err == 0)
    err = pthread_rwlock_init(lock, &attributes);
  pthread_rwlockattr_destroy(&attributes);
  return err;
}

c_fn int libunistring_glthread_recursive_lock_init_multithreaded(gl_recursive_lock_t * lock) {
  pthread_mutexattr_t attributes;
  int err = pthread_mutexattr_init(&attributes);
  if (err != 0)
    return err;
  err = pthread_mutexattr_settype(&attributes, PTHREAD_MUTEX_RECURSIVE);
  if (err != 0) {
    pthread_mutexattr_destroy(&attributes);
    return err;
  }
  err = pthread_mutex_init(lock, &attributes);
  if (err != 0) {
    pthread_mutexattr_destroy(&attributes);
    return err;
  }
  err = pthread_mutexattr_destroy(&attributes);
  if (err != 0)
    return err;
  return 0;
}

c_tu_end sourceTU

end Libunistring.LibGlthread.Lock
