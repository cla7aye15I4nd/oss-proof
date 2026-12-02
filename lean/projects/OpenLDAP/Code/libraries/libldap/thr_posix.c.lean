import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Libldap.ThrPosix

open C99

c_tu_begin sourceTU "libraries/libldap/thr_posix.c"


c_typedef unsigned long size_t;

c_proto extern int ldap_int_thread_initialize(void);

c_proto extern int ldap_int_thread_destroy(void);

c_pp "extern int sched_yield(void) __attribute__((nothrow));"
c_proto extern int sched_yield(void);

c_typedef union {
  unsigned long long __value64;
  struct {
    unsigned int __low;
    unsigned int __high;
  } __value32;
} __atomic_wide_counter;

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

c_struct __pthread_cond_s {
  __atomic_wide_counter __wseq;
  __atomic_wide_counter __g1_start;
  unsigned int __g_size[2];
  unsigned int __g1_orig_size;
  unsigned int __wrefs;
  unsigned int __g_signals[2];
  unsigned int __unused_initialized_1;
  unsigned int __unused_initialized_2;
};

c_typedef unsigned long pthread_t;

c_typedef union {
  char __size[4];
  int __align;
} pthread_mutexattr_t;

c_typedef union {
  char __size[4];
  int __align;
} pthread_condattr_t;

c_typedef unsigned int pthread_key_t;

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

c_typedef union {
  struct __pthread_cond_s __data;
  char __size[48];
  long long __align;
} pthread_cond_t;

c_typedef union {
  struct __pthread_rwlock_arch_t __data;
  char __size[56];
  long __align;
} pthread_rwlock_t;

c_typedef union {
  char __size[8];
  long __align;
} pthread_rwlockattr_t;

c_enum { PTHREAD_CREATE_JOINABLE, PTHREAD_CREATE_DETACHED };

c_enum {
  PTHREAD_MUTEX_TIMED_NP,
  PTHREAD_MUTEX_RECURSIVE_NP,
  PTHREAD_MUTEX_ERRORCHECK_NP,
  PTHREAD_MUTEX_ADAPTIVE_NP,
  PTHREAD_MUTEX_NORMAL = 0,
  PTHREAD_MUTEX_RECURSIVE = 1,
  PTHREAD_MUTEX_ERRORCHECK = 2,
  PTHREAD_MUTEX_DEFAULT = 0
};

c_pp "extern int pthread_create(pthread_t *restrict, const pthread_attr_t *restrict, void *(*)(void *), void *restrict) __attribute__((nothrow, nonnull(1, 3)));"
c_proto extern int pthread_create(pthread_t * __newthread, const pthread_attr_t * __attr, void * (*__start_routine)(void *), void * __arg);

c_pp "extern void pthread_exit(void *) __attribute__((noreturn));"
c_proto extern void pthread_exit(void * __retval);

c_proto extern int pthread_join(pthread_t __th, void * * __thread_return);

c_pp "extern int pthread_detach(pthread_t) __attribute__((nothrow));"
c_proto extern int pthread_detach(pthread_t __th);

c_pp "extern pthread_t pthread_self(void) __attribute__((nothrow, const));"
c_proto extern pthread_t pthread_self(void);

c_pp "extern int pthread_attr_init(pthread_attr_t *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int pthread_attr_init(pthread_attr_t * __attr);

c_pp "extern int pthread_attr_destroy(pthread_attr_t *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int pthread_attr_destroy(pthread_attr_t * __attr);

c_pp "extern int pthread_attr_setdetachstate(pthread_attr_t *, int) __attribute__((nothrow, nonnull(1)));"
c_proto extern int pthread_attr_setdetachstate(pthread_attr_t * __attr, int __detachstate);

c_pp "extern int pthread_attr_setguardsize(pthread_attr_t *, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern int pthread_attr_setguardsize(pthread_attr_t * __attr, size_t __guardsize);

c_pp "extern int pthread_attr_setstacksize(pthread_attr_t *, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern int pthread_attr_setstacksize(pthread_attr_t * __attr, size_t __stacksize);

c_pp "extern int pthread_getconcurrency(void) __attribute__((nothrow));"
c_proto extern int pthread_getconcurrency(void);

c_pp "extern int pthread_setconcurrency(int) __attribute__((nothrow));"
c_proto extern int pthread_setconcurrency(int __level);

c_pp "extern int pthread_mutex_init(pthread_mutex_t *, const pthread_mutexattr_t *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int pthread_mutex_init(pthread_mutex_t * __mutex, const pthread_mutexattr_t * __mutexattr);

c_pp "extern int pthread_mutex_destroy(pthread_mutex_t *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int pthread_mutex_destroy(pthread_mutex_t * __mutex);

c_pp "extern int pthread_mutex_trylock(pthread_mutex_t *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int pthread_mutex_trylock(pthread_mutex_t * __mutex);

c_pp "extern int pthread_mutex_lock(pthread_mutex_t *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int pthread_mutex_lock(pthread_mutex_t * __mutex);

c_pp "extern int pthread_mutex_unlock(pthread_mutex_t *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int pthread_mutex_unlock(pthread_mutex_t * __mutex);

c_pp "extern int pthread_mutexattr_init(pthread_mutexattr_t *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int pthread_mutexattr_init(pthread_mutexattr_t * __attr);

c_pp "extern int pthread_mutexattr_destroy(pthread_mutexattr_t *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int pthread_mutexattr_destroy(pthread_mutexattr_t * __attr);

c_pp "extern int pthread_mutexattr_settype(pthread_mutexattr_t *, int) __attribute__((nothrow, nonnull(1)));"
c_proto extern int pthread_mutexattr_settype(pthread_mutexattr_t * __attr, int __kind);

c_pp "extern int pthread_rwlock_init(pthread_rwlock_t *restrict, const pthread_rwlockattr_t *restrict) __attribute__((nothrow, nonnull(1)));"
c_proto extern int pthread_rwlock_init(pthread_rwlock_t * __rwlock, const pthread_rwlockattr_t * __attr);

c_pp "extern int pthread_rwlock_destroy(pthread_rwlock_t *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int pthread_rwlock_destroy(pthread_rwlock_t * __rwlock);

c_pp "extern int pthread_rwlock_rdlock(pthread_rwlock_t *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int pthread_rwlock_rdlock(pthread_rwlock_t * __rwlock);

c_pp "extern int pthread_rwlock_tryrdlock(pthread_rwlock_t *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int pthread_rwlock_tryrdlock(pthread_rwlock_t * __rwlock);

c_pp "extern int pthread_rwlock_wrlock(pthread_rwlock_t *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int pthread_rwlock_wrlock(pthread_rwlock_t * __rwlock);

c_pp "extern int pthread_rwlock_trywrlock(pthread_rwlock_t *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int pthread_rwlock_trywrlock(pthread_rwlock_t * __rwlock);

c_pp "extern int pthread_rwlock_unlock(pthread_rwlock_t *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int pthread_rwlock_unlock(pthread_rwlock_t * __rwlock);

c_pp "extern int pthread_cond_init(pthread_cond_t *restrict, const pthread_condattr_t *restrict) __attribute__((nothrow, nonnull(1)));"
c_proto extern int pthread_cond_init(pthread_cond_t * __cond, const pthread_condattr_t * __cond_attr);

c_pp "extern int pthread_cond_destroy(pthread_cond_t *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int pthread_cond_destroy(pthread_cond_t * __cond);

c_pp "extern int pthread_cond_signal(pthread_cond_t *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int pthread_cond_signal(pthread_cond_t * __cond);

c_pp "extern int pthread_cond_broadcast(pthread_cond_t *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int pthread_cond_broadcast(pthread_cond_t * __cond);

c_pp "extern int pthread_cond_wait(pthread_cond_t *restrict, pthread_mutex_t *restrict) __attribute__((nonnull(1, 2)));"
c_proto extern int pthread_cond_wait(pthread_cond_t * __cond, pthread_mutex_t * __mutex);

c_pp "extern int pthread_key_create(pthread_key_t *, void (*)(void *)) __attribute__((nothrow, nonnull(1)));"
c_proto extern int pthread_key_create(pthread_key_t * __key, void (*__destr_function)(void *));

c_pp "extern int pthread_key_delete(pthread_key_t) __attribute__((nothrow));"
c_proto extern int pthread_key_delete(pthread_key_t __key);

c_pp "extern void * pthread_getspecific(pthread_key_t) __attribute__((nothrow));"
c_proto extern void * pthread_getspecific(pthread_key_t __key);

c_pp "extern int pthread_setspecific(pthread_key_t, const void *) __attribute__((nothrow));"
c_proto extern int pthread_setspecific(pthread_key_t __key, const void * __pointer);

c_typedef pthread_t ldap_int_thread_t;

c_typedef pthread_mutex_t ldap_int_thread_mutex_t;

c_typedef pthread_cond_t ldap_int_thread_cond_t;

c_typedef pthread_key_t ldap_int_thread_key_t;

c_typedef pthread_rwlock_t ldap_int_thread_rdwr_t;

c_typedef ldap_int_thread_t ldap_pvt_thread_t;

c_typedef ldap_int_thread_mutex_t ldap_pvt_thread_mutex_t;

c_typedef ldap_int_thread_cond_t ldap_pvt_thread_cond_t;

c_typedef ldap_int_thread_rdwr_t ldap_pvt_thread_rdwr_t;

c_typedef ldap_int_thread_key_t ldap_pvt_thread_key_t;

c_proto extern int ldap_pvt_thread_get_concurrency(void);

c_proto extern int ldap_pvt_thread_set_concurrency(int arg0);

c_proto extern int ldap_pvt_thread_create(ldap_pvt_thread_t * thread, int detach, void * (*start_routine)(void *), void * arg);

c_proto extern void ldap_pvt_thread_exit(void * retval);

c_proto extern int ldap_pvt_thread_detach(ldap_pvt_thread_t thread);

c_proto extern int ldap_pvt_thread_join(ldap_pvt_thread_t thread, void * * status);

c_proto extern int ldap_pvt_thread_kill(ldap_pvt_thread_t thread, int signo);

c_proto extern int ldap_pvt_thread_yield(void);

c_proto extern int ldap_pvt_thread_cond_init(ldap_pvt_thread_cond_t * cond);

c_proto extern int ldap_pvt_thread_cond_destroy(ldap_pvt_thread_cond_t * cond);

c_proto extern int ldap_pvt_thread_cond_signal(ldap_pvt_thread_cond_t * cond);

c_proto extern int ldap_pvt_thread_cond_broadcast(ldap_pvt_thread_cond_t * cond);

c_proto extern int ldap_pvt_thread_cond_wait(ldap_pvt_thread_cond_t * cond, ldap_pvt_thread_mutex_t * mutex);

c_proto extern int ldap_pvt_thread_mutex_init(ldap_pvt_thread_mutex_t * mutex);

c_proto extern int ldap_pvt_thread_mutex_recursive_init(ldap_pvt_thread_mutex_t * mutex);

c_proto extern int ldap_pvt_thread_mutex_destroy(ldap_pvt_thread_mutex_t * mutex);

c_proto extern int ldap_pvt_thread_mutex_lock(ldap_pvt_thread_mutex_t * mutex);

c_proto extern int ldap_pvt_thread_mutex_trylock(ldap_pvt_thread_mutex_t * mutex);

c_proto extern int ldap_pvt_thread_mutex_unlock(ldap_pvt_thread_mutex_t * mutex);

c_proto extern ldap_pvt_thread_t ldap_pvt_thread_self(void);

c_proto extern int ldap_pvt_thread_rdwr_init(ldap_pvt_thread_rdwr_t * rdwrp);

c_proto extern int ldap_pvt_thread_rdwr_destroy(ldap_pvt_thread_rdwr_t * rdwrp);

c_proto extern int ldap_pvt_thread_rdwr_rlock(ldap_pvt_thread_rdwr_t * rdwrp);

c_proto extern int ldap_pvt_thread_rdwr_rtrylock(ldap_pvt_thread_rdwr_t * rdwrp);

c_proto extern int ldap_pvt_thread_rdwr_runlock(ldap_pvt_thread_rdwr_t * rdwrp);

c_proto extern int ldap_pvt_thread_rdwr_wlock(ldap_pvt_thread_rdwr_t * rdwrp);

c_proto extern int ldap_pvt_thread_rdwr_wtrylock(ldap_pvt_thread_rdwr_t * rdwrp);

c_proto extern int ldap_pvt_thread_rdwr_wunlock(ldap_pvt_thread_rdwr_t * rdwrp);

c_proto extern int ldap_pvt_thread_key_create(ldap_pvt_thread_key_t * keyp);

c_proto extern int ldap_pvt_thread_key_destroy(ldap_pvt_thread_key_t key);

c_proto extern int ldap_pvt_thread_key_setdata(ldap_pvt_thread_key_t key, void * data);

c_proto extern int ldap_pvt_thread_key_getdata(ldap_pvt_thread_key_t key, void * * data);

c_pp "extern int pthread_kill(pthread_t, int) __attribute__((nothrow));"
c_proto extern int pthread_kill(pthread_t __threadid, int __signo);

c_global extern int ldap_int_stackguard;

c_global static pthread_mutexattr_t mutex_attr_recursive;

c_fn int ldap_int_thread_initialize(void) {
  if (pthread_mutexattr_init(&mutex_attr_recursive))
    return -1;
  if (pthread_mutexattr_settype(&mutex_attr_recursive, PTHREAD_MUTEX_RECURSIVE))
    return -1;
  return 0;
}

c_fn int ldap_int_thread_destroy(void) {
  pthread_mutexattr_destroy(&mutex_attr_recursive);
  return 0;
}

c_fn int ldap_pvt_thread_set_concurrency(int n) {
  return pthread_setconcurrency(n);
}

c_fn int ldap_pvt_thread_get_concurrency(void) {
  return pthread_getconcurrency();
}

c_fn int ldap_pvt_thread_create(ldap_pvt_thread_t * thread, int detach, void * (*start_routine)(void *), void * arg) {
  int rtn;
  pthread_attr_t attr;
  pthread_attr_init(&attr);
  pthread_attr_setstacksize(&attr, (1 * 1024 * 1024 * (sizeof(void *))));
  if (ldap_int_stackguard)
    pthread_attr_setguardsize(&attr, (1 * 1024 * 1024 * (sizeof(void *))));
  detach = detach ? PTHREAD_CREATE_DETACHED : PTHREAD_CREATE_JOINABLE;
  pthread_attr_setdetachstate(&attr, detach);
  rtn = pthread_create(thread, &attr, start_routine, arg);
  pthread_attr_destroy(&attr);
  return rtn;
}

c_fn void ldap_pvt_thread_exit(void * retval) {
  pthread_exit(retval);
}

c_fn int ldap_pvt_thread_detach(ldap_pvt_thread_t thread) {
  return (pthread_detach(thread));
}

c_fn int ldap_pvt_thread_join(ldap_pvt_thread_t thread, void * * thread_return) {
  return (pthread_join(thread, thread_return));
}

c_fn int ldap_pvt_thread_kill(ldap_pvt_thread_t thread, int signo) {
  return (pthread_kill(thread, signo));
}

c_fn int ldap_pvt_thread_yield(void) {
  return sched_yield();
}

c_fn int ldap_pvt_thread_cond_init(ldap_pvt_thread_cond_t * cond) {
  return (pthread_cond_init(cond, ((void *)0)));
}

c_fn int ldap_pvt_thread_cond_destroy(ldap_pvt_thread_cond_t * cond) {
  return (pthread_cond_destroy(cond));
}

c_fn int ldap_pvt_thread_cond_signal(ldap_pvt_thread_cond_t * cond) {
  return (pthread_cond_signal(cond));
}

c_fn int ldap_pvt_thread_cond_broadcast(ldap_pvt_thread_cond_t * cond) {
  return (pthread_cond_broadcast(cond));
}

c_fn int ldap_pvt_thread_cond_wait(ldap_pvt_thread_cond_t * cond, ldap_pvt_thread_mutex_t * mutex) {
  return (pthread_cond_wait(cond, mutex));
}

c_fn int ldap_pvt_thread_mutex_init(ldap_pvt_thread_mutex_t * mutex) {
  return (pthread_mutex_init(mutex, ((void *)0)));
}

c_fn int ldap_pvt_thread_mutex_destroy(ldap_pvt_thread_mutex_t * mutex) {
  return (pthread_mutex_destroy(mutex));
}

c_fn int ldap_pvt_thread_mutex_lock(ldap_pvt_thread_mutex_t * mutex) {
  return (pthread_mutex_lock(mutex));
}

c_fn int ldap_pvt_thread_mutex_trylock(ldap_pvt_thread_mutex_t * mutex) {
  return (pthread_mutex_trylock(mutex));
}

c_fn int ldap_pvt_thread_mutex_unlock(ldap_pvt_thread_mutex_t * mutex) {
  return (pthread_mutex_unlock(mutex));
}

c_fn int ldap_pvt_thread_mutex_recursive_init(ldap_pvt_thread_mutex_t * mutex) {
  return (pthread_mutex_init(mutex, &mutex_attr_recursive));
}

c_fn ldap_pvt_thread_t ldap_pvt_thread_self(void) {
  return pthread_self();
}

c_fn int ldap_pvt_thread_key_create(ldap_pvt_thread_key_t * key) {
  return pthread_key_create(key, ((void *)0));
}

c_fn int ldap_pvt_thread_key_destroy(ldap_pvt_thread_key_t key) {
  return pthread_key_delete(key);
}

c_fn int ldap_pvt_thread_key_setdata(ldap_pvt_thread_key_t key, void * data) {
  return pthread_setspecific(key, data);
}

c_fn int ldap_pvt_thread_key_getdata(ldap_pvt_thread_key_t key, void * * data) {
  *data = pthread_getspecific(key);
  return 0;
}

c_fn int ldap_pvt_thread_rdwr_init(ldap_pvt_thread_rdwr_t * rw) {
  return (pthread_rwlock_init(rw, ((void *)0)));
}

c_fn int ldap_pvt_thread_rdwr_destroy(ldap_pvt_thread_rdwr_t * rw) {
  return (pthread_rwlock_destroy(rw));
}

c_fn int ldap_pvt_thread_rdwr_rlock(ldap_pvt_thread_rdwr_t * rw) {
  return (pthread_rwlock_rdlock(rw));
}

c_fn int ldap_pvt_thread_rdwr_rtrylock(ldap_pvt_thread_rdwr_t * rw) {
  return (pthread_rwlock_tryrdlock(rw));
}

c_fn int ldap_pvt_thread_rdwr_runlock(ldap_pvt_thread_rdwr_t * rw) {
  return (pthread_rwlock_unlock(rw));
}

c_fn int ldap_pvt_thread_rdwr_wlock(ldap_pvt_thread_rdwr_t * rw) {
  return (pthread_rwlock_wrlock(rw));
}

c_fn int ldap_pvt_thread_rdwr_wtrylock(ldap_pvt_thread_rdwr_t * rw) {
  return (pthread_rwlock_trywrlock(rw));
}

c_fn int ldap_pvt_thread_rdwr_wunlock(ldap_pvt_thread_rdwr_t * rw) {
  return (pthread_rwlock_unlock(rw));
}

c_tu_end sourceTU

end OpenLDAP.Libldap.ThrPosix
