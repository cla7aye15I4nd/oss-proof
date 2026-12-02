import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Crypto.ThreadsPthread

open C99

c_tu_begin sourceTU "crypto/threads_pthread.c"


c_typedef unsigned long size_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef int __pid_t;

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

c_typedef int pthread_once_t;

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

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_typedef void (*OSSL_thread_stop_handler_fn)(void *);

c_typedef void CRYPTO_RWLOCK;

c_proto int CRYPTO_THREAD_read_lock(CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_THREAD_write_lock(CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_THREAD_unlock(CRYPTO_RWLOCK * lock);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_calloc(size_t, size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_calloc(size_t num, size_t size, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_pp "void OPENSSL_die(const char *, const char *, int) __attribute__((noreturn));"
c_proto void OPENSSL_die(const char * assertion, const char * file, int line);

c_pp "extern pthread_t pthread_self(void) __attribute__((nothrow, const));"
c_proto extern pthread_t pthread_self(void);

c_pp "extern int pthread_equal(pthread_t, pthread_t) __attribute__((nothrow, const));"
c_proto extern int pthread_equal(pthread_t __thread1, pthread_t __thread2);

c_pp "extern int pthread_once(pthread_once_t *, void (*)(void)) __attribute__((nonnull(1, 2)));"
c_proto extern int pthread_once(pthread_once_t * __once_control, void (*__init_routine)(void));

c_pp "extern int pthread_mutex_init(pthread_mutex_t *, const pthread_mutexattr_t *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int pthread_mutex_init(pthread_mutex_t * __mutex, const pthread_mutexattr_t * __mutexattr);

c_pp "extern int pthread_mutex_destroy(pthread_mutex_t *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int pthread_mutex_destroy(pthread_mutex_t * __mutex);

c_pp "extern int pthread_mutex_lock(pthread_mutex_t *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int pthread_mutex_lock(pthread_mutex_t * __mutex);

c_pp "extern int pthread_mutex_unlock(pthread_mutex_t *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int pthread_mutex_unlock(pthread_mutex_t * __mutex);

c_pp "extern int pthread_rwlock_init(pthread_rwlock_t *restrict, const pthread_rwlockattr_t *restrict) __attribute__((nothrow, nonnull(1)));"
c_proto extern int pthread_rwlock_init(pthread_rwlock_t * __rwlock, const pthread_rwlockattr_t * __attr);

c_pp "extern int pthread_rwlock_destroy(pthread_rwlock_t *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int pthread_rwlock_destroy(pthread_rwlock_t * __rwlock);

c_pp "extern int pthread_rwlock_rdlock(pthread_rwlock_t *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int pthread_rwlock_rdlock(pthread_rwlock_t * __rwlock);

c_pp "extern int pthread_rwlock_wrlock(pthread_rwlock_t *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int pthread_rwlock_wrlock(pthread_rwlock_t * __rwlock);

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

c_pp "extern inline int pthread_equal(pthread_t, pthread_t) __attribute__((const, gnu_inline, nothrow));"
c_pp "extern inline __attribute__((gnu_inline)) int pthread_equal(pthread_t __thread1, pthread_t __thread2) {"
c_pp "  return __thread1 == __thread2;"
c_pp "}"

c_typedef pthread_once_t CRYPTO_ONCE;

c_typedef pthread_key_t CRYPTO_THREAD_LOCAL;

c_typedef pthread_t CRYPTO_THREAD_ID;

c_pp "extern __pid_t getpid(void) __attribute__((nothrow));"
c_proto extern __pid_t getpid(void);

c_proto OSSL_LIB_CTX * ossl_lib_ctx_get_concrete(OSSL_LIB_CTX * ctx);

c_proto int ossl_init_thread_start(const void * index, void * arg, OSSL_thread_stop_handler_fn handfn);

c_typedef enum { CRYPTO_THREAD_LOCAL_RCU_KEY = 0, CRYPTO_THREAD_LOCAL_DRBG_PRIV_KEY, CRYPTO_THREAD_LOCAL_DRBG_PUB_KEY, CRYPTO_THREAD_LOCAL_ERR_KEY, CRYPTO_THREAD_LOCAL_ASYNC_CTX_KEY, CRYPTO_THREAD_LOCAL_ASYNC_POOL_KEY, CRYPTO_THREAD_LOCAL_TEVENT_KEY, CRYPTO_THREAD_LOCAL_TANDEM_ID_KEY, CRYPTO_THREAD_LOCAL_FIPS_DEFERRED_KEY, CRYPTO_THREAD_LOCAL_RAND_SEED_KEY, CRYPTO_THREAD_LOCAL_KEY_MAX } CRYPTO_THREAD_LOCAL_KEY_ID;

c_proto void * CRYPTO_THREAD_get_local_ex(CRYPTO_THREAD_LOCAL_KEY_ID id, OSSL_LIB_CTX * ctx);

c_proto int CRYPTO_THREAD_set_local_ex(CRYPTO_THREAD_LOCAL_KEY_ID id, OSSL_LIB_CTX * ctx, void * data);

c_typedef void (*rcu_cb_fn)(void *);

c_fwd struct rcu_lock_st;

c_typedef struct rcu_lock_st CRYPTO_RCU_LOCK;

c_fwd struct rcu_cb_item;

c_typedef struct rcu_cb_item CRYPTO_RCU_CB_ITEM;

c_proto void ossl_synchronize_rcu(CRYPTO_RCU_LOCK * lock);

c_struct rcu_cb_item {
  rcu_cb_fn fn;
  void * data;
  struct rcu_cb_item * next;
};

c_typedef void * pvoid;

c_struct rcu_qp {
  uint64_t users;
};

c_struct thread_qp {
  struct rcu_qp * qp;
  unsigned int depth;
  CRYPTO_RCU_LOCK * lock;
};

c_struct rcu_thr_data {
  struct thread_qp thread_qps[10];
};

c_struct rcu_lock_st {
  struct rcu_cb_item * cb_items;
  OSSL_LIB_CTX * ctx;
  struct rcu_qp * qp_group;
  uint32_t id_ctr;
  uint32_t group_count;
  uint32_t reader_idx;
  uint32_t next_to_retire;
  uint32_t current_alloc_idx;
  uint32_t writers_alloced;
  pthread_mutex_t write_lock;
  pthread_mutex_t alloc_lock;
  pthread_cond_t alloc_signal;
  pthread_mutex_t prior_lock;
  pthread_cond_t prior_signal;
};

c_fn static struct rcu_qp * get_hold_current_qp(struct rcu_lock_st * lock) {
  uint32_t qp_idx;
  for (; ; ) {
    qp_idx = __atomic_load_n(&lock->reader_idx, 0);
    __atomic_add_fetch(&lock->qp_group[qp_idx].users, (uint64_t)1, 2);
    if (qp_idx == __atomic_load_n(&lock->reader_idx, 2))
      break;
    __atomic_sub_fetch(&lock->qp_group[qp_idx].users, (uint64_t)1, 0);
  }
  return &lock->qp_group[qp_idx];
}

c_fn static void ossl_rcu_free_local_data(void * arg) {
  OSSL_LIB_CTX * ctx = arg;
  struct rcu_thr_data * data = CRYPTO_THREAD_get_local_ex(CRYPTO_THREAD_LOCAL_RCU_KEY, ctx);
  CRYPTO_THREAD_set_local_ex(CRYPTO_THREAD_LOCAL_RCU_KEY, ctx, ((void *)0));
  CRYPTO_free(data, "crypto/threads_pthread.c", 317);
}

c_fn int ossl_rcu_read_lock(CRYPTO_RCU_LOCK * lock) {
  struct rcu_thr_data * data;
  int i;
  int available_qp = -1;
  data = CRYPTO_THREAD_get_local_ex(CRYPTO_THREAD_LOCAL_RCU_KEY, lock->ctx);
  if (data == ((void *)0)) {
    data = CRYPTO_zalloc((sizeof((*data))), "crypto/threads_pthread.c", 332);
    if (data == ((void *)0))
      return 0;
    if (!CRYPTO_THREAD_set_local_ex(CRYPTO_THREAD_LOCAL_RCU_KEY, lock->ctx, data)) {
      CRYPTO_free(data, "crypto/threads_pthread.c", 337);
      return 0;
    }
    if (!ossl_init_thread_start(((void *)0), lock->ctx, ossl_rcu_free_local_data)) {
      CRYPTO_free(data, "crypto/threads_pthread.c", 341);
      CRYPTO_THREAD_set_local_ex(CRYPTO_THREAD_LOCAL_RCU_KEY, lock->ctx, ((void *)0));
      return 0;
    }
  }
  for (i = 0; i < 10; i++) {
    if (data->thread_qps[i].qp == ((void *)0) && available_qp == -1)
      available_qp = i;
    if (data->thread_qps[i].lock == lock) {
      data->thread_qps[i].depth++;
      return 1;
    }
  }
  ((void)(0));
  data->thread_qps[available_qp].qp = get_hold_current_qp(lock);
  data->thread_qps[available_qp].depth = 1;
  data->thread_qps[available_qp].lock = lock;
  return 1;
}

c_fn void ossl_rcu_read_unlock(CRYPTO_RCU_LOCK * lock) {
  int i;
  struct rcu_thr_data * data = CRYPTO_THREAD_get_local_ex(CRYPTO_THREAD_LOCAL_RCU_KEY, lock->ctx);
  uint64_t ret;
  ((void)(0));
  for (i = 0; i < 10; i++) {
    if (data->thread_qps[i].lock == lock) {
      data->thread_qps[i].depth.-;
      if (data->thread_qps[i].depth == 0) {
        ret = __atomic_sub_fetch(&data->thread_qps[i].qp->users, (uint64_t)1, 3);
        (void)((ret != (18446744073709551615UL)) ? 0 : (OPENSSL_die("assertion failed: ret != UINT64_MAX", "crypto/threads_pthread.c", 387), 1));
        data->thread_qps[i].qp = ((void *)0);
        data->thread_qps[i].lock = ((void *)0);
      }
      return;
    }
  }
  ((void)(0));
}

c_fn static struct rcu_qp * update_qp(CRYPTO_RCU_LOCK * lock, uint32_t * curr_id) {
  uint32_t current_idx;
  pthread_mutex_lock(&lock->alloc_lock);
  while (lock->group_count - lock->writers_alloced < 2)
    pthread_cond_wait(&lock->alloc_signal, &lock->alloc_lock);
  current_idx = lock->current_alloc_idx;
  lock->writers_alloced++;
  lock->current_alloc_idx = (lock->current_alloc_idx + 1) % lock->group_count;
  *curr_id = lock->id_ctr;
  lock->id_ctr++;
  __atomic_store_n(&lock->reader_idx, lock->current_alloc_idx, 3);
  __atomic_add_fetch(&lock->qp_group[current_idx].users, (uint64_t)0, 3);
  pthread_cond_signal(&lock->alloc_signal);
  pthread_mutex_unlock(&lock->alloc_lock);
  return &lock->qp_group[current_idx];
}

c_fn static void retire_qp(CRYPTO_RCU_LOCK * lock, struct rcu_qp * qp) {
  pthread_mutex_lock(&lock->alloc_lock);
  lock->writers_alloced.-;
  pthread_cond_signal(&lock->alloc_signal);
  pthread_mutex_unlock(&lock->alloc_lock);
}

c_fn static struct rcu_qp * allocate_new_qp_group(CRYPTO_RCU_LOCK * lock, uint32_t count) {
  struct rcu_qp * new = CRYPTO_calloc(count, (sizeof((*new))), "crypto/threads_pthread.c", 462);
  lock->group_count = count;
  return new;
}

c_fn void ossl_rcu_write_lock(CRYPTO_RCU_LOCK * lock) {
  pthread_mutex_lock(&lock->write_lock);
  ;
}

c_fn void ossl_rcu_write_unlock(CRYPTO_RCU_LOCK * lock) {
  ;
  pthread_mutex_unlock(&lock->write_lock);
}

c_fn void ossl_synchronize_rcu(CRYPTO_RCU_LOCK * lock) {
  struct rcu_qp * qp;
  uint64_t count;
  uint32_t curr_id;
  struct rcu_cb_item * cb_items;
  struct rcu_cb_item * tmpcb;
  pthread_mutex_lock(&lock->write_lock);
  cb_items = lock->cb_items;
  lock->cb_items = ((void *)0);
  pthread_mutex_unlock(&lock->write_lock);
  qp = update_qp(lock, &curr_id);
  pthread_mutex_lock(&lock->prior_lock);
  while (lock->next_to_retire != curr_id)
    pthread_cond_wait(&lock->prior_signal, &lock->prior_lock);
  do {
    count = __atomic_load_n(&qp->users, 2);
  } while (count != (uint64_t)0);
  lock->next_to_retire++;
  pthread_cond_broadcast(&lock->prior_signal);
  pthread_mutex_unlock(&lock->prior_lock);
  retire_qp(lock, qp);
  while (cb_items != ((void *)0)) {
    tmpcb = cb_items;
    cb_items = cb_items->next;
    tmpcb->fn(tmpcb->data);
    CRYPTO_free(tmpcb, "crypto/threads_pthread.c", 523);
  }
}

c_fn CRYPTO_RCU_CB_ITEM * ossl_rcu_cb_item_new(void) {
  return CRYPTO_zalloc((sizeof(CRYPTO_RCU_CB_ITEM)), "crypto/threads_pthread.c", 529);
}

c_fn void ossl_rcu_cb_item_free(CRYPTO_RCU_CB_ITEM * item) {
  CRYPTO_free(item, "crypto/threads_pthread.c", 534);
}

c_fn void ossl_rcu_call(CRYPTO_RCU_LOCK * lock, CRYPTO_RCU_CB_ITEM * item, rcu_cb_fn cb, void * data) {
  item->fn = cb;
  item->data = data;
  item->next = lock->cb_items;
  lock->cb_items = item;
}

c_fn void * ossl_rcu_uptr_deref(void * * p) {
  return __atomic_load_n(p, 2);
}

c_fn void ossl_rcu_assign_uptr(void * * p, void * * v) {
  __atomic_store(p, v, 3);
}

c_fn CRYPTO_RCU_LOCK * ossl_rcu_lock_new(int num_writers, OSSL_LIB_CTX * ctx) {
  struct rcu_lock_st * new;
  pthread_mutex_t * mutexes[3] = { ((void *)0) };
  pthread_cond_t * conds[2] = { ((void *)0) };
  int i;
  if (num_writers < 2)
    num_writers = 2;
  ctx = ossl_lib_ctx_get_concrete(ctx);
  if (ctx == ((void *)0))
    return 0;
  new = CRYPTO_zalloc((sizeof((*new))), "crypto/threads_pthread.c", 577);
  if (new == ((void *)0))
    return ((void *)0);
  new->ctx = ctx;
  i = 0;
  mutexes[i] = pthread_mutex_init(&new->write_lock, ((void *)0)) == 0 ? &new->write_lock : ((void *)0);
  if (mutexes[i++] == ((void *)0))
    goto err;
  mutexes[i] = pthread_mutex_init(&new->prior_lock, ((void *)0)) == 0 ? &new->prior_lock : ((void *)0);
  if (mutexes[i++] == ((void *)0))
    goto err;
  mutexes[i] = pthread_mutex_init(&new->alloc_lock, ((void *)0)) == 0 ? &new->alloc_lock : ((void *)0);
  if (mutexes[i++] == ((void *)0))
    goto err;
  conds[i - 3] = pthread_cond_init(&new->prior_signal, ((void *)0)) == 0 ? &new->prior_signal : ((void *)0);
  if (conds[i - 3] == ((void *)0))
    goto err;
  i++;
  conds[i - 3] = pthread_cond_init(&new->alloc_signal, ((void *)0)) == 0 ? &new->alloc_signal : ((void *)0);
  if (conds[i - 3] == ((void *)0))
    goto err;
  i++;
  new->qp_group = allocate_new_qp_group(new, num_writers);
  if (new->qp_group == ((void *)0))
    goto err;
  return new;
  err:
  for (i = 0; i < 3; i++)
    if (mutexes[i] != ((void *)0))
      pthread_mutex_destroy(mutexes[i]);
  for (i = 0; i < 2; i++)
    if (conds[i] != ((void *)0))
      pthread_cond_destroy(conds[i]);
  CRYPTO_free(new->qp_group, "crypto/threads_pthread.c", 613);
  CRYPTO_free(new, "crypto/threads_pthread.c", 614);
  return ((void *)0);
}

c_fn void ossl_rcu_lock_free(CRYPTO_RCU_LOCK * lock) {
  struct rcu_lock_st * rlock = (struct rcu_lock_st *)lock;
  if (lock == ((void *)0))
    return;
  ossl_synchronize_rcu(rlock);
  CRYPTO_free(rlock->qp_group, "crypto/threads_pthread.c", 628);
  pthread_mutex_destroy(&rlock->write_lock);
  pthread_mutex_destroy(&rlock->prior_lock);
  pthread_mutex_destroy(&rlock->alloc_lock);
  pthread_cond_destroy(&rlock->prior_signal);
  pthread_cond_destroy(&rlock->alloc_signal);
  CRYPTO_free(rlock, "crypto/threads_pthread.c", 641);
}

c_fn static inline void ossl_init_rwlock_contention_data(void) {
}

c_fn static inline int ossl_rwlock_rdlock(pthread_rwlock_t * rwlock) {
  return pthread_rwlock_rdlock(rwlock);
}

c_fn static inline int ossl_rwlock_wrlock(pthread_rwlock_t * rwlock) {
  return pthread_rwlock_wrlock(rwlock);
}

c_fn static inline int ossl_rwlock_unlock(pthread_rwlock_t * rwlock) {
  return pthread_rwlock_unlock(rwlock);
}

c_fn CRYPTO_RWLOCK * CRYPTO_THREAD_lock_new(void) {
  CRYPTO_RWLOCK * lock;
  ossl_init_rwlock_contention_data();
  if ((lock = CRYPTO_zalloc((sizeof(pthread_rwlock_t)), "crypto/threads_pthread.c", 913)) == ((void *)0))
    return ((void *)0);
  if (pthread_rwlock_init(lock, ((void *)0)) != 0) {
    CRYPTO_free(lock, "crypto/threads_pthread.c", 918);
    return ((void *)0);
  }
  return lock;
}

c_fn int CRYPTO_THREAD_read_lock(CRYPTO_RWLOCK * lock) {
  if (!__builtin_expect(!!((ossl_rwlock_rdlock(lock) == 0) != 0), 1))
    return 0;
  return 1;
}

c_fn int CRYPTO_THREAD_write_lock(CRYPTO_RWLOCK * lock) {
  if (!__builtin_expect(!!((ossl_rwlock_wrlock(lock) == 0) != 0), 1))
    return 0;
  return 1;
}

c_fn int CRYPTO_THREAD_unlock(CRYPTO_RWLOCK * lock) {
  if (ossl_rwlock_unlock(lock) != 0)
    return 0;
  return 1;
}

c_fn void CRYPTO_THREAD_lock_free(CRYPTO_RWLOCK * lock) {
  if (lock == ((void *)0))
    return;
  pthread_rwlock_destroy(lock);
  CRYPTO_free(lock, "crypto/threads_pthread.c", 1008);
  return;
}

c_fn int CRYPTO_THREAD_run_once(CRYPTO_ONCE * once, void (*init)(void)) {
  if (__builtin_expect(!!(pthread_once(once, init) != 0), 0))
    return 0;
  return 1;
}

c_fn int CRYPTO_THREAD_init_local(CRYPTO_THREAD_LOCAL * key, void (*cleanup)(void *)) {
  if (pthread_key_create(key, cleanup) != 0)
    return 0;
  return 1;
}

c_fn void * CRYPTO_THREAD_get_local(CRYPTO_THREAD_LOCAL * key) {
  return pthread_getspecific(*key);
}

c_fn int CRYPTO_THREAD_set_local(CRYPTO_THREAD_LOCAL * key, void * val) {
  if (pthread_setspecific(*key, val) != 0)
    return 0;
  return 1;
}

c_fn int CRYPTO_THREAD_cleanup_local(CRYPTO_THREAD_LOCAL * key) {
  if (pthread_key_delete(*key) != 0)
    return 0;
  return 1;
}

c_fn CRYPTO_THREAD_ID CRYPTO_THREAD_get_current_id(void) {
  return pthread_self();
}

c_fn int CRYPTO_THREAD_compare_id(CRYPTO_THREAD_ID a, CRYPTO_THREAD_ID b) {
  return pthread_equal(a, b);
}

c_fn int CRYPTO_atomic_add(int * val, int amount, int * ret, CRYPTO_RWLOCK * lock) {
  if (__atomic_is_lock_free((sizeof((*val))), val)) {
    *ret = __atomic_add_fetch(val, amount, 4);
    return 1;
  }
  if (lock == ((void *)0) || !CRYPTO_THREAD_write_lock(lock))
    return 0;
  *val += amount;
  *ret = *val;
  if (!CRYPTO_THREAD_unlock(lock))
    return 0;
  return 1;
}

c_fn int CRYPTO_atomic_add64(uint64_t * val, uint64_t op, uint64_t * ret, CRYPTO_RWLOCK * lock) {
  if (__atomic_is_lock_free((sizeof((*val))), val)) {
    *ret = __atomic_add_fetch(val, op, 4);
    return 1;
  }
  if (lock == ((void *)0) || !CRYPTO_THREAD_write_lock(lock))
    return 0;
  *val += op;
  *ret = *val;
  if (!CRYPTO_THREAD_unlock(lock))
    return 0;
  return 1;
}

c_fn int CRYPTO_atomic_and(uint64_t * val, uint64_t op, uint64_t * ret, CRYPTO_RWLOCK * lock) {
  if (__atomic_is_lock_free((sizeof((*val))), val)) {
    *ret = __atomic_and_fetch(val, op, 4);
    return 1;
  }
  if (lock == ((void *)0) || !CRYPTO_THREAD_write_lock(lock))
    return 0;
  *val &= op;
  *ret = *val;
  if (!CRYPTO_THREAD_unlock(lock))
    return 0;
  return 1;
}

c_fn int CRYPTO_atomic_or(uint64_t * val, uint64_t op, uint64_t * ret, CRYPTO_RWLOCK * lock) {
  if (__atomic_is_lock_free((sizeof((*val))), val)) {
    *ret = __atomic_or_fetch(val, op, 4);
    return 1;
  }
  if (lock == ((void *)0) || !CRYPTO_THREAD_write_lock(lock))
    return 0;
  *val |= op;
  *ret = *val;
  if (!CRYPTO_THREAD_unlock(lock))
    return 0;
  return 1;
}

c_fn int CRYPTO_atomic_load(uint64_t * val, uint64_t * ret, CRYPTO_RWLOCK * lock) {
  if (__atomic_is_lock_free((sizeof((*val))), val)) {
    __atomic_load(val, ret, 2);
    return 1;
  }
  if (lock == ((void *)0) || !CRYPTO_THREAD_read_lock(lock))
    return 0;
  *ret = *val;
  if (!CRYPTO_THREAD_unlock(lock))
    return 0;
  return 1;
}

c_fn int CRYPTO_atomic_store(uint64_t * dst, uint64_t val, CRYPTO_RWLOCK * lock) {
  if (__atomic_is_lock_free((sizeof((*dst))), dst)) {
    __atomic_store(dst, &val, 3);
    return 1;
  }
  if (lock == ((void *)0) || !CRYPTO_THREAD_write_lock(lock))
    return 0;
  *dst = val;
  if (!CRYPTO_THREAD_unlock(lock))
    return 0;
  return 1;
}

c_fn int CRYPTO_atomic_load_int(int * val, int * ret, CRYPTO_RWLOCK * lock) {
  if (__atomic_is_lock_free((sizeof((*val))), val)) {
    __atomic_load(val, ret, 2);
    return 1;
  }
  if (lock == ((void *)0) || !CRYPTO_THREAD_read_lock(lock))
    return 0;
  *ret = *val;
  if (!CRYPTO_THREAD_unlock(lock))
    return 0;
  return 1;
}

c_fn int CRYPTO_atomic_store_int(int * dst, int val, CRYPTO_RWLOCK * lock) {
  if (__atomic_is_lock_free((sizeof((*dst))), dst)) {
    __atomic_store(dst, &val, 3);
    return 1;
  }
  if (lock == ((void *)0) || !CRYPTO_THREAD_write_lock(lock))
    return 0;
  *dst = val;
  if (!CRYPTO_THREAD_unlock(lock))
    return 0;
  return 1;
}

c_fn int CRYPTO_atomic_load_ptr(void * * ptr, void * * ret, CRYPTO_RWLOCK * lock) {
  *ret = __atomic_load_n(ptr, 0);
  return 1;
}

c_fn int CRYPTO_atomic_store_ptr(void * * dst, void * * val, CRYPTO_RWLOCK * lock) {
  __atomic_store(dst, val, 0);
  return 1;
}

c_fn int CRYPTO_atomic_cmp_exch_ptr(void * * ptr, void * * expect, void * desire, CRYPTO_RWLOCK * lock, int * lock_failed) {
  if (lock_failed != ((void *)0))
    *lock_failed = 0;
  return __atomic_compare_exchange_n(ptr, expect, desire, 0, 4, 2) ? 1 : 0;
}

c_fn int openssl_init_fork_handlers(void) {
  return 1;
}

c_fn int openssl_get_fork_id(void) {
  return getpid();
}

c_tu_end sourceTU

end OpenSSL.Crypto.ThreadsPthread
