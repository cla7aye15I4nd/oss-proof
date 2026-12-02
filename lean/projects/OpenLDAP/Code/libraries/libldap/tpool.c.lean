import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Libldap.Tpool

open C99

c_tu_begin sourceTU "libraries/libldap/tpool.c"


c_typedef unsigned long size_t;

c_typedef int __sig_atomic_t;

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_typedef __sig_atomic_t sig_atomic_t;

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

c_typedef unsigned int pthread_key_t;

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

c_typedef unsigned long ber_len_t;

c_proto extern void * ber_memalloc_x(ber_len_t s, void * ctx);

c_proto extern void * ber_memrealloc_x(void * p, ber_len_t s, void * ctx);

c_proto extern void * ber_memcalloc_x(ber_len_t n, ber_len_t s, void * ctx);

c_proto extern void ber_memfree_x(void * p, void * ctx);

c_typedef pthread_t ldap_int_thread_t;

c_typedef pthread_mutex_t ldap_int_thread_mutex_t;

c_typedef pthread_cond_t ldap_int_thread_cond_t;

c_typedef pthread_key_t ldap_int_thread_key_t;

c_proto extern int ldap_int_thread_pool_startup(void);

c_proto extern int ldap_int_thread_pool_shutdown(void);

c_fwd struct ldap_int_thread_pool_s;

c_typedef struct ldap_int_thread_pool_s * ldap_int_thread_pool_t;

c_typedef ldap_int_thread_t ldap_pvt_thread_t;

c_typedef ldap_int_thread_mutex_t ldap_pvt_thread_mutex_t;

c_typedef ldap_int_thread_cond_t ldap_pvt_thread_cond_t;

c_typedef ldap_int_thread_key_t ldap_pvt_thread_key_t;

c_proto extern int ldap_pvt_thread_create(ldap_pvt_thread_t * thread, int detach, void * (*start_routine)(void *), void * arg);

c_proto extern void ldap_pvt_thread_exit(void * retval);

c_proto extern int ldap_pvt_thread_detach(ldap_pvt_thread_t thread);

c_proto extern int ldap_pvt_thread_join(ldap_pvt_thread_t thread, void * * status);

c_proto extern int ldap_pvt_thread_cond_init(ldap_pvt_thread_cond_t * cond);

c_proto extern int ldap_pvt_thread_cond_destroy(ldap_pvt_thread_cond_t * cond);

c_proto extern int ldap_pvt_thread_cond_signal(ldap_pvt_thread_cond_t * cond);

c_proto extern int ldap_pvt_thread_cond_broadcast(ldap_pvt_thread_cond_t * cond);

c_proto extern int ldap_pvt_thread_cond_wait(ldap_pvt_thread_cond_t * cond, ldap_pvt_thread_mutex_t * mutex);

c_proto extern int ldap_pvt_thread_mutex_init(ldap_pvt_thread_mutex_t * mutex);

c_proto extern int ldap_pvt_thread_mutex_destroy(ldap_pvt_thread_mutex_t * mutex);

c_proto extern int ldap_pvt_thread_mutex_lock(ldap_pvt_thread_mutex_t * mutex);

c_proto extern int ldap_pvt_thread_mutex_unlock(ldap_pvt_thread_mutex_t * mutex);

c_proto extern ldap_pvt_thread_t ldap_pvt_thread_self(void);

c_proto extern int ldap_pvt_thread_key_create(ldap_pvt_thread_key_t * keyp);

c_proto extern int ldap_pvt_thread_key_destroy(ldap_pvt_thread_key_t key);

c_proto extern int ldap_pvt_thread_key_setdata(ldap_pvt_thread_key_t key, void * data);

c_proto extern int ldap_pvt_thread_key_getdata(ldap_pvt_thread_key_t key, void * * data);

c_typedef ldap_int_thread_pool_t ldap_pvt_thread_pool_t;

c_typedef_fn void * ldap_pvt_thread_start_t(void *, void *);

c_typedef_fn int ldap_pvt_thread_walk_t(ldap_pvt_thread_start_t *, void *, void *);

c_typedef_fn void ldap_pvt_thread_pool_keyfree_t(void *, void *);

c_proto extern int ldap_pvt_thread_pool_init(ldap_pvt_thread_pool_t * pool_out, int max_threads, int max_pending);

c_proto extern int ldap_pvt_thread_pool_init_q(ldap_pvt_thread_pool_t * pool_out, int max_threads, int max_pending, int num_qs);

c_proto extern int ldap_pvt_thread_pool_submit(ldap_pvt_thread_pool_t * pool, ldap_pvt_thread_start_t * start, void * arg);

c_proto extern int ldap_pvt_thread_pool_submit2(ldap_pvt_thread_pool_t * pool, ldap_pvt_thread_start_t * start, void * arg, void * * cookie);

c_proto extern int ldap_pvt_thread_pool_retract(void * cookie);

c_proto extern int ldap_pvt_thread_pool_walk(ldap_pvt_thread_pool_t * pool, ldap_pvt_thread_start_t * start, ldap_pvt_thread_walk_t * cb, void * arg);

c_proto extern int ldap_pvt_thread_pool_maxthreads(ldap_pvt_thread_pool_t * pool, int max_threads);

c_proto extern int ldap_pvt_thread_pool_queues(ldap_pvt_thread_pool_t * pool, int numqs);

c_typedef enum { LDAP_PVT_THREAD_POOL_PARAM_UNKNOWN = -1, LDAP_PVT_THREAD_POOL_PARAM_MAX, LDAP_PVT_THREAD_POOL_PARAM_MAX_PENDING, LDAP_PVT_THREAD_POOL_PARAM_OPEN, LDAP_PVT_THREAD_POOL_PARAM_STARTING, LDAP_PVT_THREAD_POOL_PARAM_ACTIVE, LDAP_PVT_THREAD_POOL_PARAM_PAUSING, LDAP_PVT_THREAD_POOL_PARAM_PENDING, LDAP_PVT_THREAD_POOL_PARAM_BACKLOAD, LDAP_PVT_THREAD_POOL_PARAM_ACTIVE_MAX, LDAP_PVT_THREAD_POOL_PARAM_PENDING_MAX, LDAP_PVT_THREAD_POOL_PARAM_BACKLOAD_MAX, LDAP_PVT_THREAD_POOL_PARAM_STATE, LDAP_PVT_THREAD_POOL_PARAM_PAUSED } ldap_pvt_thread_pool_param_t;

c_proto extern int ldap_pvt_thread_pool_query(ldap_pvt_thread_pool_t * pool, ldap_pvt_thread_pool_param_t param, void * value);

c_proto extern int ldap_pvt_thread_pool_pausing(ldap_pvt_thread_pool_t * pool);

c_proto extern int ldap_pvt_thread_pool_backload(ldap_pvt_thread_pool_t * pool);

c_proto extern void ldap_pvt_thread_pool_idle(ldap_pvt_thread_pool_t * pool);

c_proto extern void ldap_pvt_thread_pool_unidle(ldap_pvt_thread_pool_t * pool);

c_proto extern int ldap_pvt_thread_pool_pausequery(ldap_pvt_thread_pool_t * pool);

c_proto extern int ldap_pvt_thread_pool_pausewait(ldap_pvt_thread_pool_t * pool);

c_proto extern int ldap_pvt_thread_pool_pausecheck_native(ldap_pvt_thread_pool_t * pool);

c_proto extern int ldap_pvt_thread_pool_pause(ldap_pvt_thread_pool_t * pool);

c_proto extern int ldap_pvt_thread_pool_resume(ldap_pvt_thread_pool_t * pool);

c_proto extern int ldap_pvt_thread_pool_destroy(ldap_pvt_thread_pool_t * pool, int run_pending);

c_proto extern int ldap_pvt_thread_pool_close(ldap_pvt_thread_pool_t * pool, int run_pending);

c_proto extern int ldap_pvt_thread_pool_free(ldap_pvt_thread_pool_t * pool);

c_proto extern int ldap_pvt_thread_pool_getkey(void * ctx, void * key, void * * data, ldap_pvt_thread_pool_keyfree_t * * kfree);

c_proto extern int ldap_pvt_thread_pool_setkey(void * ctx, void * key, void * data, ldap_pvt_thread_pool_keyfree_t * kfree, void * * olddatap, ldap_pvt_thread_pool_keyfree_t * * oldkfreep);

c_proto extern void ldap_pvt_thread_pool_purgekey(void * key);

c_proto extern void * ldap_pvt_thread_pool_context(void);

c_proto extern void ldap_pvt_thread_pool_context_reset(void * key);

c_proto extern ldap_pvt_thread_t ldap_pvt_thread_pool_tid(void * ctx);

c_struct ldap_int_tpool_key_s {
  void * ltk_key;
  void * ltk_data;
  ldap_pvt_thread_pool_keyfree_t * ltk_free;
};

c_typedef struct ldap_int_tpool_key_s ldap_int_tpool_key_t;

c_enum { NOT_PAUSED = 0, WANT_PAUSE = 1, PAUSED = 2 };

c_fwd struct ldap_int_thread_poolq_s;

c_struct ldap_int_thread_userctx_s {
  struct ldap_int_thread_poolq_s * ltu_pq;
  ldap_pvt_thread_t ltu_id;
  ldap_int_tpool_key_t ltu_key[32];
};

c_typedef struct ldap_int_thread_userctx_s ldap_int_thread_userctx_t;

c_struct c2lean_anon_1 {
  ldap_int_thread_userctx_t * ctx;
};

c_global static struct c2lean_anon_1 thread_keys[1024];

c_struct ldap_int_thread_task_s {
  union {
    struct {
      struct ldap_int_thread_task_s * stqe_next;
    } q;
    struct {
      struct ldap_int_thread_task_s * sle_next;
    } l;
  } ltt_next;
  ldap_pvt_thread_start_t * ltt_start_routine;
  void * ltt_arg;
  struct ldap_int_thread_poolq_s * ltt_queue;
};

c_typedef struct ldap_int_thread_task_s ldap_int_thread_task_t;

c_struct tcq {
  struct ldap_int_thread_task_s * stqh_first;
  struct ldap_int_thread_task_s * * stqh_last;
};

c_typedef struct tcq ldap_int_tpool_plist_t;

c_fwd struct tcl;

c_struct tcl {
  struct ldap_int_thread_task_s * slh_first;
};

c_struct ldap_int_thread_poolq_s {
  void * ltp_free;
  struct ldap_int_thread_pool_s * ltp_pool;
  ldap_pvt_thread_mutex_t ltp_mutex;
  ldap_pvt_thread_cond_t ltp_cond;
  ldap_int_tpool_plist_t * ltp_work_list;
  ldap_int_tpool_plist_t ltp_pending_list;
  struct tcl ltp_free_list;
  int ltp_max_count;
  int ltp_max_pending;
  int ltp_pending_count;
  int ltp_active_count;
  int ltp_open_count;
  int ltp_starting;
  int ltp_last_valid;
  ldap_pvt_thread_t ltp_last;
};

c_struct ldap_int_thread_pool_s {
  struct {
    struct ldap_int_thread_pool_s * stqe_next;
  } ltp_next;
  struct ldap_int_thread_poolq_s * * ltp_wqs;
  int ltp_numqs;
  ldap_pvt_thread_mutex_t ltp_mutex;
  ldap_pvt_thread_cond_t ltp_cond;
  ldap_pvt_thread_cond_t ltp_pcond;
  int ltp_active_queues;
  int ltp_finishing;
  volatile sig_atomic_t ltp_pause;
  int ltp_max_count;
  int ltp_conf_max_count;
  int ltp_max_pending;
};

c_global static ldap_int_tpool_plist_t empty_pending_list = { ((void *)0), &(empty_pending_list).stqh_first };

c_global static int ldap_int_has_thread_pool = 0;

c_struct tpq {
  struct ldap_int_thread_pool_s * stqh_first;
  struct ldap_int_thread_pool_s * * stqh_last;
};

c_global static struct tpq ldap_int_thread_pool_list = { ((void *)0), &(ldap_int_thread_pool_list).stqh_first };

c_global static ldap_pvt_thread_mutex_t ldap_pvt_thread_pool_mutex;

c_proto static void * ldap_int_thread_pool_wrapper(void * pool);

c_global static ldap_pvt_thread_key_t ldap_tpool_key;

c_global static ldap_int_thread_userctx_t ldap_int_main_thrctx;

c_fn int ldap_int_thread_pool_startup(void) {
  ldap_int_main_thrctx.ltu_id = ldap_pvt_thread_self();
  ldap_pvt_thread_key_create(&ldap_tpool_key);
  return ldap_pvt_thread_mutex_init(&ldap_pvt_thread_pool_mutex);
}

c_fn int ldap_int_thread_pool_shutdown(void) {
  struct ldap_int_thread_pool_s * pool;
  while ((pool = ((&ldap_int_thread_pool_list)->stqh_first)) != ((void *)0)) {
    (ldap_pvt_thread_pool_destroy)(&pool, 0);
  }
  ldap_pvt_thread_mutex_destroy(&ldap_pvt_thread_pool_mutex);
  ldap_pvt_thread_key_destroy(ldap_tpool_key);
  return (0);
}

c_fn int ldap_pvt_thread_pool_init_q(ldap_pvt_thread_pool_t * tpool, int max_threads, int max_pending, int numqs) {
  ldap_pvt_thread_pool_t pool;
  struct ldap_int_thread_poolq_s * pq;
  int i;
  int rc;
  int rem_thr;
  int rem_pend;
  ((void)(sizeof(((!ldap_int_has_thread_pool) ? 1 : 0))), __c_stmt_expr({ if (!ldap_int_has_thread_pool) { } else __assert_fail("!ldap_int_has_thread_pool", "tpool.c", 236, __PRETTY_FUNCTION__); }));
  if (!(0 <= max_threads && max_threads <= 1024))
    max_threads = 0;
  if (!(1 <= max_pending && max_pending <= (2147483647 / 2)))
    max_pending = (2147483647 / 2);
  *tpool = ((void *)0);
  pool = (ldap_pvt_thread_pool_t)(ber_memcalloc_x((1), ((sizeof(struct ldap_int_thread_pool_s))), ((void *)0)));
  if (pool == ((void *)0))
    return (-1);
  pool->ltp_wqs = (ber_memalloc_x((numqs * (sizeof(struct ldap_int_thread_poolq_s *))), ((void *)0)));
  if (pool->ltp_wqs == ((void *)0)) {
    (ber_memfree_x((pool), ((void *)0)));
    return (-1);
  }
  for (i = 0; i < numqs; i++) {
    char * ptr = (ber_memcalloc_x((1), ((sizeof(struct ldap_int_thread_poolq_s)) + 64 - 1), ((void *)0)));
    if (ptr == ((void *)0)) {
      for (.-i; i >= 0; i.-)
        (ber_memfree_x((pool->ltp_wqs[i]->ltp_free), ((void *)0)));
      (ber_memfree_x((pool->ltp_wqs), ((void *)0)));
      (ber_memfree_x((pool), ((void *)0)));
      return (-1);
    }
    pool->ltp_wqs[i] = (struct ldap_int_thread_poolq_s *)(((size_t)ptr + 64 - 1) & ~(64 - 1));
    pool->ltp_wqs[i]->ltp_free = ptr;
  }
  pool->ltp_numqs = numqs;
  pool->ltp_conf_max_count = max_threads;
  if (!max_threads)
    max_threads = 1024;
  rc = ldap_pvt_thread_mutex_init(&pool->ltp_mutex);
  if (rc != 0) {
    fail:
    for (i = 0; i < numqs; i++)
      (ber_memfree_x((pool->ltp_wqs[i]->ltp_free), ((void *)0)));
    (ber_memfree_x((pool->ltp_wqs), ((void *)0)));
    (ber_memfree_x((pool), ((void *)0)));
    return (rc);
  }
  rc = ldap_pvt_thread_cond_init(&pool->ltp_cond);
  if (rc != 0)
    goto fail;
  rc = ldap_pvt_thread_cond_init(&pool->ltp_pcond);
  if (rc != 0)
    goto fail;
  rem_thr = max_threads % numqs;
  rem_pend = max_pending % numqs;
  for (i = 0; i < numqs; i++) {
    pq = pool->ltp_wqs[i];
    pq->ltp_pool = pool;
    rc = ldap_pvt_thread_mutex_init(&pq->ltp_mutex);
    if (rc != 0)
      return (rc);
    rc = ldap_pvt_thread_cond_init(&pq->ltp_cond);
    if (rc != 0)
      return (rc);
    do {
      (&pq->ltp_pending_list)->stqh_first = ((void *)0);
      (&pq->ltp_pending_list)->stqh_last = &(&pq->ltp_pending_list)->stqh_first;
    } while (0);
    pq->ltp_work_list = &pq->ltp_pending_list;
    {
      (&pq->ltp_free_list)->slh_first = ((void *)0);
    }
    ;
    pq->ltp_max_count = max_threads / numqs;
    if (rem_thr) {
      pq->ltp_max_count++;
      rem_thr.-;
    }
    pq->ltp_max_pending = max_pending / numqs;
    if (rem_pend) {
      pq->ltp_max_pending++;
      rem_pend.-;
    }
  }
  ldap_int_has_thread_pool = 1;
  pool->ltp_max_count = max_threads;
  pool->ltp_max_pending = max_pending;
  ldap_pvt_thread_mutex_lock(&ldap_pvt_thread_pool_mutex);
  do {
    (pool)->ltp_next.stqe_next = ((void *)0);
    *(&ldap_int_thread_pool_list)->stqh_last = (pool);
    (&ldap_int_thread_pool_list)->stqh_last = &(pool)->ltp_next.stqe_next;
  } while (0);
  ldap_pvt_thread_mutex_unlock(&ldap_pvt_thread_pool_mutex);
  *tpool = pool;
  return (0);
}

c_fn int ldap_pvt_thread_pool_init(ldap_pvt_thread_pool_t * tpool, int max_threads, int max_pending) {
  return ldap_pvt_thread_pool_init_q(tpool, max_threads, max_pending, 1);
}

c_fn int ldap_pvt_thread_pool_submit(ldap_pvt_thread_pool_t * tpool, ldap_pvt_thread_start_t * start_routine, void * arg) {
  return ldap_pvt_thread_pool_submit2(tpool, start_routine, arg, ((void *)0));
}

c_fn int ldap_pvt_thread_pool_submit2(ldap_pvt_thread_pool_t * tpool, ldap_pvt_thread_start_t * start_routine, void * arg, void * * cookie) {
  struct ldap_int_thread_pool_s * pool;
  struct ldap_int_thread_poolq_s * pq;
  ldap_int_thread_task_t * task;
  ldap_pvt_thread_t thr;
  int i;
  int j;
  if (tpool == ((void *)0))
    return (-1);
  pool = *tpool;
  if (pool == ((void *)0))
    return (-1);
  if (pool->ltp_numqs > 1) {
    int min = pool->ltp_wqs[0]->ltp_max_pending + pool->ltp_wqs[0]->ltp_max_count;
    int min_x = 0;
    int cnt;
    for (i = 0; i < pool->ltp_numqs; i++) {
      if (!pool->ltp_wqs[i]->ltp_active_count) {
        min_x = i;
        break;
      }
      cnt = pool->ltp_wqs[i]->ltp_active_count + pool->ltp_wqs[i]->ltp_pending_count;
      if (cnt < min) {
        min = cnt;
        min_x = i;
      }
    }
    i = min_x;
  } else
    i = 0;
  j = i;
  while (1) {
    ldap_pvt_thread_mutex_lock(&pool->ltp_wqs[i]->ltp_mutex);
    if (pool->ltp_wqs[i]->ltp_pending_count < pool->ltp_wqs[i]->ltp_max_pending) {
      break;
    }
    ldap_pvt_thread_mutex_unlock(&pool->ltp_wqs[i]->ltp_mutex);
    i++;
    i %= pool->ltp_numqs;
    if (i == j)
      return -1;
  }
  pq = pool->ltp_wqs[i];
  task = ((&pq->ltp_free_list)->slh_first);
  if (task) {
    do {
      (&pq->ltp_free_list)->slh_first = (&pq->ltp_free_list)->slh_first->ltt_next.l.sle_next;
    } while (0);
  } else {
    task = (ldap_int_thread_task_t *)(ber_memalloc_x(((sizeof((*task)))), ((void *)0)));
    if (task == ((void *)0))
      goto failed;
  }
  task->ltt_start_routine = start_routine;
  task->ltt_arg = arg;
  task->ltt_queue = pq;
  if (cookie)
    *cookie = task;
  pq->ltp_pending_count++;
  do {
    (task)->ltt_next.q.stqe_next = ((void *)0);
    *(&pq->ltp_pending_list)->stqh_last = (task);
    (&pq->ltp_pending_list)->stqh_last = &(task)->ltt_next.q.stqe_next;
  } while (0);
  if (pool->ltp_pause)
    goto done;
  if (pq->ltp_open_count < pq->ltp_active_count + pq->ltp_pending_count && pq->ltp_open_count < pq->ltp_max_count) {
    pq->ltp_starting++;
    pq->ltp_open_count++;
    if (0 != ldap_pvt_thread_create(&thr, 0, ldap_int_thread_pool_wrapper, pq)) {
      pq->ltp_starting.-;
      pq->ltp_open_count.-;
      if (pq->ltp_open_count == 0) {
        ldap_int_thread_task_t * ptr;
        ldap_pvt_thread_cond_signal(&pq->ltp_cond);
        for ((ptr) = (&pq->ltp_pending_list)->stqh_first; (ptr); (ptr) = (ptr)->ltt_next.q.stqe_next)
          if (ptr == task)
            break;
        if (ptr == task) {
          pq->ltp_pending_count.-;
          do {
            if ((&pq->ltp_pending_list)->stqh_first == (task)) {
              do {
                if (((&pq->ltp_pending_list)->stqh_first = (&pq->ltp_pending_list)->stqh_first->ltt_next.q.stqe_next) == ((void *)0))
                  (&pq->ltp_pending_list)->stqh_last = &(&pq->ltp_pending_list)->stqh_first;
              } while (0);
            } else {
              struct ldap_int_thread_task_s * curelm = (&pq->ltp_pending_list)->stqh_first;
              while (curelm->ltt_next.q.stqe_next != (task))
                curelm = curelm->ltt_next.q.stqe_next;
              if ((curelm->ltt_next.q.stqe_next = curelm->ltt_next.q.stqe_next->ltt_next.q.stqe_next) == ((void *)0))
                (&pq->ltp_pending_list)->stqh_last = &(curelm)->ltt_next.q.stqe_next;
            }
          } while (0);
          do {
            (task)->ltt_next.l.sle_next = (&pq->ltp_free_list)->slh_first;
            (&pq->ltp_free_list)->slh_first = (task);
          } while (0);
          goto failed;
        }
      }
    }
  }
  ldap_pvt_thread_cond_signal(&pq->ltp_cond);
  done:
  ldap_pvt_thread_mutex_unlock(&pq->ltp_mutex);
  return (0);
  failed:
  ldap_pvt_thread_mutex_unlock(&pq->ltp_mutex);
  return (-1);
}

c_fn static void * no_task(void * ctx, void * arg) {
  return ((void *)0);
}

c_fn int ldap_pvt_thread_pool_retract(void * cookie) {
  ldap_int_thread_task_t * task;
  ldap_int_thread_task_t * ttmp;
  struct ldap_int_thread_poolq_s * pq;
  if (cookie == ((void *)0))
    return (-1);
  ttmp = cookie;
  pq = ttmp->ltt_queue;
  if (pq == ((void *)0))
    return (-1);
  ldap_pvt_thread_mutex_lock(&pq->ltp_mutex);
  for ((task) = (&pq->ltp_pending_list)->stqh_first; (task); (task) = (task)->ltt_next.q.stqe_next)
    if (task == ttmp) {
      task->ltt_start_routine = no_task;
      task->ltt_arg = ((void *)0);
      break;
    }
  ldap_pvt_thread_mutex_unlock(&pq->ltp_mutex);
  return task != ((void *)0);
}

c_fn int ldap_pvt_thread_pool_walk(ldap_pvt_thread_pool_t * tpool, ldap_pvt_thread_start_t * start, ldap_pvt_thread_walk_t * cb, void * arg) {
  struct ldap_int_thread_pool_s * pool;
  struct ldap_int_thread_poolq_s * pq;
  ldap_int_thread_task_t * task;
  int i;
  if (tpool == ((void *)0))
    return (-1);
  pool = *tpool;
  if (pool == ((void *)0))
    return (-1);
  ldap_pvt_thread_mutex_lock(&pool->ltp_mutex);
  ((void)(sizeof(((pool->ltp_pause == PAUSED) ? 1 : 0))), __c_stmt_expr({ if (pool->ltp_pause == PAUSED) { } else __assert_fail("pool->ltp_pause == PAUSED", "tpool.c", 547, __PRETTY_FUNCTION__); }));
  ldap_pvt_thread_mutex_unlock(&pool->ltp_mutex);
  for (i = 0; i < pool->ltp_numqs; i++) {
    pq = pool->ltp_wqs[i];
    for ((task) = (&pq->ltp_pending_list)->stqh_first; (task); (task) = (task)->ltt_next.q.stqe_next) {
      if (task->ltt_start_routine == start) {
        if (cb(task->ltt_start_routine, task->ltt_arg, arg)) {
          task->ltt_start_routine = no_task;
          task->ltt_arg = ((void *)0);
        }
      }
    }
  }
  return 0;
}

c_fn int ldap_pvt_thread_pool_queues(ldap_pvt_thread_pool_t * tpool, int numqs) {
  struct ldap_int_thread_pool_s * pool;
  struct ldap_int_thread_poolq_s * pq;
  int i;
  int rc;
  int rem_thr;
  int rem_pend;
  if (numqs < 1 || tpool == ((void *)0))
    return (-1);
  pool = *tpool;
  if (pool == ((void *)0))
    return (-1);
  if (numqs < pool->ltp_numqs) {
    for (i = numqs; i < pool->ltp_numqs; i++)
      pool->ltp_wqs[i]->ltp_max_count = 0;
  } else
    if (numqs > pool->ltp_numqs) {
      struct ldap_int_thread_poolq_s * * wqs;
      wqs = (ber_memrealloc_x((pool->ltp_wqs), (numqs * (sizeof(struct ldap_int_thread_poolq_s *))), ((void *)0)));
      if (wqs == ((void *)0))
        return (-1);
      pool->ltp_wqs = wqs;
      for (i = pool->ltp_numqs; i < numqs; i++) {
        char * ptr = (ber_memcalloc_x((1), ((sizeof(struct ldap_int_thread_poolq_s)) + 64 - 1), ((void *)0)));
        if (ptr == ((void *)0)) {
          for (; i < numqs; i++)
            pool->ltp_wqs[i] = ((void *)0);
          return (-1);
        }
        pq = (struct ldap_int_thread_poolq_s *)(((size_t)ptr + 64 - 1) & ~(64 - 1));
        pq->ltp_free = ptr;
        pool->ltp_wqs[i] = pq;
        pq->ltp_pool = pool;
        rc = ldap_pvt_thread_mutex_init(&pq->ltp_mutex);
        if (rc != 0)
          return (rc);
        rc = ldap_pvt_thread_cond_init(&pq->ltp_cond);
        if (rc != 0)
          return (rc);
        do {
          (&pq->ltp_pending_list)->stqh_first = ((void *)0);
          (&pq->ltp_pending_list)->stqh_last = &(&pq->ltp_pending_list)->stqh_first;
        } while (0);
        pq->ltp_work_list = &pq->ltp_pending_list;
        {
          (&pq->ltp_free_list)->slh_first = ((void *)0);
        }
        ;
      }
    }
  rem_thr = pool->ltp_max_count % numqs;
  rem_pend = pool->ltp_max_pending % numqs;
  for (i = 0; i < numqs; i++) {
    pq = pool->ltp_wqs[i];
    pq->ltp_max_count = pool->ltp_max_count / numqs;
    if (rem_thr) {
      pq->ltp_max_count++;
      rem_thr.-;
    }
    pq->ltp_max_pending = pool->ltp_max_pending / numqs;
    if (rem_pend) {
      pq->ltp_max_pending++;
      rem_pend.-;
    }
  }
  pool->ltp_numqs = numqs;
  return 0;
}

c_fn int ldap_pvt_thread_pool_maxthreads(ldap_pvt_thread_pool_t * tpool, int max_threads) {
  struct ldap_int_thread_pool_s * pool;
  struct ldap_int_thread_poolq_s * pq;
  int remthr;
  int i;
  if (!(0 <= max_threads && max_threads <= 1024))
    max_threads = 0;
  if (tpool == ((void *)0))
    return (-1);
  pool = *tpool;
  if (pool == ((void *)0))
    return (-1);
  pool->ltp_conf_max_count = max_threads;
  if (!max_threads)
    max_threads = 1024;
  pool->ltp_max_count = max_threads;
  remthr = max_threads % pool->ltp_numqs;
  max_threads /= pool->ltp_numqs;
  for (i = 0; i < pool->ltp_numqs; i++) {
    pq = pool->ltp_wqs[i];
    pq->ltp_max_count = max_threads;
    if (remthr) {
      pq->ltp_max_count++;
      remthr.-;
    }
  }
  return (0);
}

c_fn int ldap_pvt_thread_pool_query(ldap_pvt_thread_pool_t * tpool, ldap_pvt_thread_pool_param_t param, void * value) {
  struct ldap_int_thread_pool_s * pool;
  int count = -1;
  if (tpool == ((void *)0) || value == ((void *)0)) {
    return -1;
  }
  pool = *tpool;
  if (pool == ((void *)0)) {
    return 0;
  }
  switch (param) {
  case LDAP_PVT_THREAD_POOL_PARAM_MAX:
    count = pool->ltp_conf_max_count;
  break;
  case LDAP_PVT_THREAD_POOL_PARAM_MAX_PENDING:
    count = pool->ltp_max_pending;
  if (count < 0)
    count = -count;
  if (count == (2147483647 / 2))
    count = 0;
  break;
  case LDAP_PVT_THREAD_POOL_PARAM_PAUSING:
    ldap_pvt_thread_mutex_lock(&pool->ltp_mutex);
  count = (pool->ltp_pause != 0);
  ldap_pvt_thread_mutex_unlock(&pool->ltp_mutex);
  break;
  case LDAP_PVT_THREAD_POOL_PARAM_OPEN:
  case LDAP_PVT_THREAD_POOL_PARAM_STARTING:
  case LDAP_PVT_THREAD_POOL_PARAM_ACTIVE:
  case LDAP_PVT_THREAD_POOL_PARAM_PENDING:
  case LDAP_PVT_THREAD_POOL_PARAM_BACKLOAD:
    {
      int i;
      count = 0;
      for (i = 0; i < pool->ltp_numqs; i++) {
        struct ldap_int_thread_poolq_s * pq = pool->ltp_wqs[i];
        ldap_pvt_thread_mutex_lock(&pq->ltp_mutex);
        switch (param) {
        case LDAP_PVT_THREAD_POOL_PARAM_OPEN:
          count += pq->ltp_open_count;
        break;
        case LDAP_PVT_THREAD_POOL_PARAM_STARTING:
          count += pq->ltp_starting;
        break;
        case LDAP_PVT_THREAD_POOL_PARAM_ACTIVE:
          count += pq->ltp_active_count;
        break;
        case LDAP_PVT_THREAD_POOL_PARAM_PENDING:
          count += pq->ltp_pending_count;
        break;
        case LDAP_PVT_THREAD_POOL_PARAM_BACKLOAD:
          count += pq->ltp_pending_count + pq->ltp_active_count;
        break;
        default:
          break;
        }
        ldap_pvt_thread_mutex_unlock(&pq->ltp_mutex);
      }
      if (count < 0)
        count = -count;
    }
  break;
  case LDAP_PVT_THREAD_POOL_PARAM_ACTIVE_MAX:
    break;
  case LDAP_PVT_THREAD_POOL_PARAM_PENDING_MAX:
    break;
  case LDAP_PVT_THREAD_POOL_PARAM_BACKLOAD_MAX:
    break;
  case LDAP_PVT_THREAD_POOL_PARAM_STATE:
    if (pool->ltp_pause)
      *((char * *)value) = "pausing";
    else
      if (!pool->ltp_finishing)
        *((char * *)value) = "running";
      else {
        int i;
        for (i = 0; i < pool->ltp_numqs; i++)
          if (pool->ltp_wqs[i]->ltp_pending_count)
            break;
        if (i < pool->ltp_numqs)
          *((char * *)value) = "finishing";
        else
          *((char * *)value) = "stopping";
      }
  break;
  case LDAP_PVT_THREAD_POOL_PARAM_PAUSED:
    ldap_pvt_thread_mutex_lock(&pool->ltp_mutex);
  count = (pool->ltp_pause == PAUSED);
  ldap_pvt_thread_mutex_unlock(&pool->ltp_mutex);
  break;
  case LDAP_PVT_THREAD_POOL_PARAM_UNKNOWN:
    break;
  }
  if (count > -1) {
    *((int *)value) = count;
  }
  return (count == -1 ? -1 : 0);
}

c_fn int ldap_pvt_thread_pool_pausing(ldap_pvt_thread_pool_t * tpool) {
  int rc = -1;
  struct ldap_int_thread_pool_s * pool;
  if (tpool != ((void *)0) && (pool = *tpool) != ((void *)0)) {
    rc = (pool->ltp_pause != 0);
  }
  return rc;
}

c_fn int ldap_pvt_thread_pool_backload(ldap_pvt_thread_pool_t * tpool) {
  int rc;
  int count;
  rc = ldap_pvt_thread_pool_query(tpool, LDAP_PVT_THREAD_POOL_PARAM_BACKLOAD, (void *)&count);
  if (rc == 0) {
    return count;
  }
  return rc;
}

c_fn int ldap_pvt_thread_pool_destroy(ldap_pvt_thread_pool_t * tpool, int run_pending) {
  int rc;
  if ((rc = ldap_pvt_thread_pool_close(tpool, run_pending))) {
    return rc;
  }
  return ldap_pvt_thread_pool_free(tpool);
}

c_fn int ldap_pvt_thread_pool_close(ldap_pvt_thread_pool_t * tpool, int run_pending) {
  struct ldap_int_thread_pool_s * pool;
  struct ldap_int_thread_pool_s * pptr;
  struct ldap_int_thread_poolq_s * pq;
  ldap_int_thread_task_t * task;
  int i;
  if (tpool == ((void *)0))
    return (-1);
  pool = *tpool;
  if (pool == ((void *)0))
    return (-1);
  ldap_pvt_thread_mutex_lock(&ldap_pvt_thread_pool_mutex);
  for ((pptr) = (&ldap_int_thread_pool_list)->stqh_first; (pptr); (pptr) = (pptr)->ltp_next.stqe_next)
    if (pptr == pool)
      break;
  ldap_pvt_thread_mutex_unlock(&ldap_pvt_thread_pool_mutex);
  if (pool != pptr)
    return (-1);
  ldap_pvt_thread_mutex_lock(&pool->ltp_mutex);
  pool->ltp_finishing = 1;
  if (pool->ltp_max_pending > 0)
    pool->ltp_max_pending = -pool->ltp_max_pending;
  ldap_pvt_thread_cond_broadcast(&pool->ltp_cond);
  ldap_pvt_thread_mutex_unlock(&pool->ltp_mutex);
  for (i = 0; i < pool->ltp_numqs; i++) {
    pq = pool->ltp_wqs[i];
    ldap_pvt_thread_mutex_lock(&pq->ltp_mutex);
    if (pq->ltp_max_pending > 0)
      pq->ltp_max_pending = -pq->ltp_max_pending;
    if (!run_pending) {
      while ((task = ((&pq->ltp_pending_list)->stqh_first)) != ((void *)0)) {
        do {
          if (((&pq->ltp_pending_list)->stqh_first = (&pq->ltp_pending_list)->stqh_first->ltt_next.q.stqe_next) == ((void *)0))
            (&pq->ltp_pending_list)->stqh_last = &(&pq->ltp_pending_list)->stqh_first;
        } while (0);
        (ber_memfree_x((task), ((void *)0)));
      }
      pq->ltp_pending_count = 0;
    }
    while (pq->ltp_open_count) {
      ldap_pvt_thread_cond_broadcast(&pq->ltp_cond);
      ldap_pvt_thread_cond_wait(&pq->ltp_cond, &pq->ltp_mutex);
    }
    while ((task = ((&pq->ltp_free_list)->slh_first)) != ((void *)0)) {
      do {
        (&pq->ltp_free_list)->slh_first = (&pq->ltp_free_list)->slh_first->ltt_next.l.sle_next;
      } while (0);
      (ber_memfree_x((task), ((void *)0)));
    }
    if (pq->ltp_last_valid) {
      pq->ltp_last_valid = 0;
      ldap_pvt_thread_join(pq->ltp_last, ((void *)0));
    }
    ldap_pvt_thread_mutex_unlock(&pq->ltp_mutex);
  }
  return (0);
}

c_fn int ldap_pvt_thread_pool_free(ldap_pvt_thread_pool_t * tpool) {
  struct ldap_int_thread_pool_s * pool;
  struct ldap_int_thread_pool_s * pptr;
  struct ldap_int_thread_poolq_s * pq;
  int i;
  if (tpool == ((void *)0))
    return (-1);
  pool = *tpool;
  if (pool == ((void *)0))
    return (-1);
  ldap_pvt_thread_mutex_lock(&ldap_pvt_thread_pool_mutex);
  for ((pptr) = (&ldap_int_thread_pool_list)->stqh_first; (pptr); (pptr) = (pptr)->ltp_next.stqe_next)
    if (pptr == pool)
      break;
  if (pptr == pool)
    do {
      if ((&ldap_int_thread_pool_list)->stqh_first == (pool)) {
        do {
          if (((&ldap_int_thread_pool_list)->stqh_first = (&ldap_int_thread_pool_list)->stqh_first->ltp_next.stqe_next) == ((void *)0))
            (&ldap_int_thread_pool_list)->stqh_last = &(&ldap_int_thread_pool_list)->stqh_first;
        } while (0);
      } else {
        struct ldap_int_thread_pool_s * curelm = (&ldap_int_thread_pool_list)->stqh_first;
        while (curelm->ltp_next.stqe_next != (pool))
          curelm = curelm->ltp_next.stqe_next;
        if ((curelm->ltp_next.stqe_next = curelm->ltp_next.stqe_next->ltp_next.stqe_next) == ((void *)0))
          (&ldap_int_thread_pool_list)->stqh_last = &(curelm)->ltp_next.stqe_next;
      }
    } while (0);
  ldap_pvt_thread_mutex_unlock(&ldap_pvt_thread_pool_mutex);
  if (pool != pptr)
    return (-1);
  ldap_pvt_thread_cond_destroy(&pool->ltp_pcond);
  ldap_pvt_thread_cond_destroy(&pool->ltp_cond);
  ldap_pvt_thread_mutex_destroy(&pool->ltp_mutex);
  for (i = 0; i < pool->ltp_numqs; i++) {
    pq = pool->ltp_wqs[i];
    ((void)(sizeof(((!pq->ltp_open_count) ? 1 : 0))), __c_stmt_expr({ if (!pq->ltp_open_count) { } else __assert_fail("!pq->ltp_open_count", "tpool.c", 941, __PRETTY_FUNCTION__); }));
    ((void)(sizeof(((((&pq->ltp_free_list)->slh_first == ((void *)0))) ? 1 : 0))), __c_stmt_expr({ if ((&pq->ltp_free_list)->slh_first == ((void *)0)) { } else __assert_fail("LDAP_SLIST_EMPTY(&pq->ltp_free_list)", "tpool.c", 942, __PRETTY_FUNCTION__); }));
    ldap_pvt_thread_cond_destroy(&pq->ltp_cond);
    ldap_pvt_thread_mutex_destroy(&pq->ltp_mutex);
    if (pq->ltp_free) {
      (ber_memfree_x((pq->ltp_free), ((void *)0)));
    }
  }
  (ber_memfree_x((pool->ltp_wqs), ((void *)0)));
  (ber_memfree_x((pool), ((void *)0)));
  *tpool = ((void *)0);
  ldap_int_has_thread_pool = 0;
  return (0);
}

c_fn static void * ldap_int_thread_pool_wrapper(void * xpool) {
  struct ldap_int_thread_poolq_s * pq = xpool;
  struct ldap_int_thread_pool_s * pool = pq->ltp_pool;
  ldap_int_thread_task_t * task;
  ldap_int_tpool_plist_t * work_list;
  ldap_int_thread_userctx_t ctx;
  ldap_int_thread_userctx_t * kctx;
  unsigned int i;
  unsigned int keyslot;
  unsigned int hash;
  int pool_lock = 0;
  int freeme = 0;
  ((void)(sizeof(((pool != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (pool != ((void *)0)) { } else __assert_fail("pool != NULL", "tpool.c", 969, __PRETTY_FUNCTION__); }));
  for (i = 0; i < 32; i++) {
    ctx.ltu_key[i].ltk_key = ((void *)0);
  }
  ctx.ltu_pq = pq;
  ctx.ltu_id = ldap_pvt_thread_self();
  do {
    const unsigned char * ptr_ = (const unsigned char *)&(ctx.ltu_id);
    unsigned int i_;
    for (i_ = 0, (hash) = ptr_[0]; ++i_ < (sizeof((ctx.ltu_id))); )
      (hash) += ((hash) << 5) ^ ptr_[i_];
  } while (0);
  ldap_pvt_thread_key_setdata(ldap_tpool_key, &ctx);
  if (pool->ltp_pause) {
    ldap_pvt_thread_mutex_lock(&pool->ltp_mutex);
    while (pool->ltp_pause)
      ldap_pvt_thread_cond_wait(&pool->ltp_cond, &pool->ltp_mutex);
    ldap_pvt_thread_mutex_unlock(&pool->ltp_mutex);
  }
  ldap_pvt_thread_mutex_lock(&ldap_pvt_thread_pool_mutex);
  for (keyslot = hash & (1024 - 1); (kctx = thread_keys[keyslot].ctx) && kctx != (&ldap_int_main_thrctx + 1); keyslot = (keyslot + 1) & (1024 - 1))
    ;
  thread_keys[keyslot].ctx = &ctx;
  ldap_pvt_thread_mutex_unlock(&ldap_pvt_thread_pool_mutex);
  ldap_pvt_thread_mutex_lock(&pq->ltp_mutex);
  pq->ltp_starting.-;
  pq->ltp_active_count++;
  for (; ; ) {
    work_list = pq->ltp_work_list;
    task = ((work_list)->stqh_first);
    if (task == ((void *)0)) {
      if (.-(pq->ltp_active_count) < 1) {
        if (pool->ltp_pause) {
          ldap_pvt_thread_mutex_unlock(&pq->ltp_mutex);
          ldap_pvt_thread_mutex_lock(&pool->ltp_mutex);
          pool_lock = 1;
          if (.-(pool->ltp_active_queues) < 1) {
            ldap_pvt_thread_cond_signal(&pool->ltp_pcond);
          }
        }
      }
      do {
        if (pool->ltp_finishing || pq->ltp_open_count > pq->ltp_max_count) {
          goto done;
        }
        if (pool_lock) {
          ldap_pvt_thread_cond_wait(&pool->ltp_cond, &pool->ltp_mutex);
          if (!pool->ltp_pause) {
            ldap_pvt_thread_mutex_unlock(&pool->ltp_mutex);
            ldap_pvt_thread_mutex_lock(&pq->ltp_mutex);
            pool_lock = 0;
          }
        } else
          ldap_pvt_thread_cond_wait(&pq->ltp_cond, &pq->ltp_mutex);
        work_list = pq->ltp_work_list;
        task = ((work_list)->stqh_first);
      } while (task == ((void *)0));
      if (pool_lock) {
        ldap_pvt_thread_mutex_unlock(&pool->ltp_mutex);
        ldap_pvt_thread_mutex_lock(&pq->ltp_mutex);
        pool_lock = 0;
      }
      pq->ltp_active_count++;
    }
    do {
      if (((work_list)->stqh_first = (work_list)->stqh_first->ltt_next.q.stqe_next) == ((void *)0))
        (work_list)->stqh_last = &(work_list)->stqh_first;
    } while (0);
    pq->ltp_pending_count.-;
    ldap_pvt_thread_mutex_unlock(&pq->ltp_mutex);
    task->ltt_start_routine(&ctx, task->ltt_arg);
    ldap_pvt_thread_mutex_lock(&pq->ltp_mutex);
    do {
      (task)->ltt_next.l.sle_next = (&pq->ltp_free_list)->slh_first;
      (&pq->ltp_free_list)->slh_first = (task);
    } while (0);
  }
  done:
  ldap_pvt_thread_mutex_lock(&ldap_pvt_thread_pool_mutex);
  ldap_pvt_thread_pool_context_reset(&ctx);
  thread_keys[keyslot].ctx = (&ldap_int_main_thrctx + 1);
  ldap_pvt_thread_mutex_unlock(&ldap_pvt_thread_pool_mutex);
  pq->ltp_open_count.-;
  if (pq->ltp_open_count == 0) {
    if (pool->ltp_finishing) {
      pq->ltp_last = ctx.ltu_id;
      pq->ltp_last_valid = 1;
      ldap_pvt_thread_cond_signal(&pq->ltp_cond);
    } else {
      ldap_pvt_thread_detach(ctx.ltu_id);
      freeme = 1;
    }
  } else {
    ldap_pvt_thread_detach(ctx.ltu_id);
  }
  if (pool_lock)
    ldap_pvt_thread_mutex_unlock(&pool->ltp_mutex);
  else
    ldap_pvt_thread_mutex_unlock(&pq->ltp_mutex);
  if (freeme) {
    ldap_pvt_thread_cond_destroy(&pq->ltp_cond);
    ldap_pvt_thread_mutex_destroy(&pq->ltp_mutex);
    (ber_memfree_x((pq->ltp_free), ((void *)0)));
    pq->ltp_free = ((void *)0);
  }
  ldap_pvt_thread_exit(((void *)0));
  return (((void *)0));
}

c_fn static int handle_pause(ldap_pvt_thread_pool_t * tpool, int pause_type) {
  struct ldap_int_thread_pool_s * pool;
  struct ldap_int_thread_poolq_s * pq;
  int ret = 0;
  int pause;
  int max_ltp_pause;
  if (tpool == ((void *)0))
    return (-1);
  pool = *tpool;
  if (pool == ((void *)0))
    return (0);
  if (pause_type == 32 && !pool->ltp_pause)
    return (0);
  {
    ldap_int_thread_userctx_t * ctx = ldap_pvt_thread_pool_context();
    pq = ctx->ltu_pq;
    if (!pq)
      return (-1);
  }
  max_ltp_pause = pause_type == ((16) | ((16) & (8 | 16) ? 8 - 1 : 32)) ? WANT_PAUSE : NOT_PAUSED;
  ldap_pvt_thread_mutex_lock(&pool->ltp_mutex);
  pause = pool->ltp_pause;
  pause_type -= pause;
  if (pause_type & 8) {
    int do_pool = 0;
    ldap_pvt_thread_mutex_lock(&pq->ltp_mutex);
    pq->ltp_pending_count++;
    pq->ltp_active_count.-;
    if (pause && pq->ltp_active_count < 1) {
      do_pool = 1;
    }
    ldap_pvt_thread_mutex_unlock(&pq->ltp_mutex);
    if (do_pool) {
      pool->ltp_active_queues.-;
      if (pool->ltp_active_queues < 1)
        ldap_pvt_thread_cond_signal(&pool->ltp_pcond);
    }
  }
  if (pause_type & 16) {
    if (pause > max_ltp_pause) {
      ret = 1;
      do {
        ldap_pvt_thread_cond_wait(&pool->ltp_cond, &pool->ltp_mutex);
      } while (pool->ltp_pause > max_ltp_pause);
    }
    ldap_pvt_thread_mutex_lock(&pq->ltp_mutex);
    pq->ltp_pending_count.-;
    pq->ltp_active_count++;
    ldap_pvt_thread_mutex_unlock(&pq->ltp_mutex);
  }
  if (pause_type & 64) {
    int i;
    int j;
    ret = 0;
    ((void)(sizeof(((!pool->ltp_pause) ? 1 : 0))), __c_stmt_expr({ if (!pool->ltp_pause) { } else __assert_fail("!pool->ltp_pause", "tpool.c", 1192, __PRETTY_FUNCTION__); }));
    pool->ltp_pause = WANT_PAUSE;
    pool->ltp_active_queues = 0;
    for (i = 0; i < pool->ltp_numqs; i++)
      if (pool->ltp_wqs[i] == pq)
        break;
    ldap_pvt_thread_mutex_lock(&pq->ltp_mutex);
    pq->ltp_active_count.-;
    j = i;
    do {
      pq = pool->ltp_wqs[j];
      if (j != i)
        ldap_pvt_thread_mutex_lock(&pq->ltp_mutex);
      pq->ltp_work_list = &empty_pending_list;
      if (pq->ltp_active_count > 0)
        pool->ltp_active_queues++;
      ldap_pvt_thread_mutex_unlock(&pq->ltp_mutex);
      if (pool->ltp_numqs > 1) {
        j++;
        j %= pool->ltp_numqs;
      }
    } while (j != i);
    while (pool->ltp_active_queues > 0)
      ldap_pvt_thread_cond_wait(&pool->ltp_pcond, &pool->ltp_mutex);
    pool->ltp_wqs[i]->ltp_active_count++;
    ((void)(sizeof(((pool->ltp_pause == WANT_PAUSE) ? 1 : 0))), __c_stmt_expr({ if (pool->ltp_pause == WANT_PAUSE) { } else __assert_fail("pool->ltp_pause == WANT_PAUSE", "tpool.c", 1229, __PRETTY_FUNCTION__); }));
    pool->ltp_pause = PAUSED;
  }
  ldap_pvt_thread_mutex_unlock(&pool->ltp_mutex);
  return (ret);
}

c_fn void ldap_pvt_thread_pool_idle(ldap_pvt_thread_pool_t * tpool) {
  handle_pause(tpool, ((8) | ((8) & (8 | 16) ? 8 - 1 : 32)));
}

c_fn void ldap_pvt_thread_pool_unidle(ldap_pvt_thread_pool_t * tpool) {
  handle_pause(tpool, ((16) | ((16) & (8 | 16) ? 8 - 1 : 32)));
}

c_fn int ldap_pvt_thread_pool_pausewait(ldap_pvt_thread_pool_t * tpool) {
  return handle_pause(tpool, ((32) | ((32) & (8 | 16) ? 8 - 1 : 32)));
}

c_fn int ldap_pvt_thread_pool_pausequery(ldap_pvt_thread_pool_t * tpool) {
  struct ldap_int_thread_pool_s * pool;
  if (!tpool)
    return -1;
  pool = *tpool;
  if (!pool)
    return 0;
  return pool->ltp_pause != 0;
}

c_fn int ldap_pvt_thread_pool_pausecheck_native(ldap_pvt_thread_pool_t * tpool) {
  struct ldap_int_thread_pool_s * pool;
  if (tpool == ((void *)0))
    return (-1);
  pool = *tpool;
  if (pool == ((void *)0))
    return (0);
  if (!pool->ltp_pause)
    return (0);
  ldap_pvt_thread_mutex_lock(&pool->ltp_mutex);
  while (pool->ltp_pause)
    ldap_pvt_thread_cond_wait(&pool->ltp_cond, &pool->ltp_mutex);
  ldap_pvt_thread_mutex_unlock(&pool->ltp_mutex);
  return 1;
}

c_fn int ldap_pvt_thread_pool_pause(ldap_pvt_thread_pool_t * tpool) {
  return handle_pause(tpool, ((64) | ((64) & (8 | 16) ? 8 - 1 : 32)));
}

c_fn int ldap_pvt_thread_pool_resume(ldap_pvt_thread_pool_t * tpool) {
  struct ldap_int_thread_pool_s * pool;
  struct ldap_int_thread_poolq_s * pq;
  int i;
  if (tpool == ((void *)0))
    return (-1);
  pool = *tpool;
  if (pool == ((void *)0))
    return (0);
  ldap_pvt_thread_mutex_lock(&pool->ltp_mutex);
  ((void)(sizeof(((pool->ltp_pause == PAUSED) ? 1 : 0))), __c_stmt_expr({ if (pool->ltp_pause == PAUSED) { } else __assert_fail("pool->ltp_pause == PAUSED", "tpool.c", 1332, __PRETTY_FUNCTION__); }));
  pool->ltp_pause = 0;
  for (i = 0; i < pool->ltp_numqs; i++) {
    pq = pool->ltp_wqs[i];
    pq->ltp_work_list = &pq->ltp_pending_list;
    ldap_pvt_thread_cond_broadcast(&pq->ltp_cond);
  }
  ldap_pvt_thread_cond_broadcast(&pool->ltp_cond);
  ldap_pvt_thread_mutex_unlock(&pool->ltp_mutex);
  return (0);
}

c_fn int ldap_pvt_thread_pool_getkey(void * xctx, void * key, void * * data, ldap_pvt_thread_pool_keyfree_t * * kfree) {
  ldap_int_thread_userctx_t * ctx = xctx;
  int i;
  if (!ctx || !key || !data)
    return 22;
  for (i = 0; i < 32 && ctx->ltu_key[i].ltk_key; i++) {
    if (ctx->ltu_key[i].ltk_key == key) {
      *data = ctx->ltu_key[i].ltk_data;
      if (kfree)
        *kfree = ctx->ltu_key[i].ltk_free;
      return 0;
    }
  }
  return 2;
}

c_fn static void clear_key_idx(ldap_int_thread_userctx_t * ctx, int i) {
  for (; i < 32 - 1 && ctx->ltu_key[i + 1].ltk_key; i++)
    ctx->ltu_key[i] = ctx->ltu_key[i + 1];
  ctx->ltu_key[i].ltk_key = ((void *)0);
}

c_fn int ldap_pvt_thread_pool_setkey(void * xctx, void * key, void * data, ldap_pvt_thread_pool_keyfree_t * kfree, void * * olddatap, ldap_pvt_thread_pool_keyfree_t * * oldkfreep) {
  ldap_int_thread_userctx_t * ctx = xctx;
  int i;
  int found;
  if (!ctx || !key)
    return 22;
  for (i = found = 0; i < 32; i++) {
    if (ctx->ltu_key[i].ltk_key == key) {
      found = 1;
      break;
    } else
      if (!ctx->ltu_key[i].ltk_key) {
        break;
      }
  }
  if (olddatap) {
    if (found) {
      *olddatap = ctx->ltu_key[i].ltk_data;
    } else {
      *olddatap = ((void *)0);
    }
  }
  if (oldkfreep) {
    if (found) {
      *oldkfreep = ctx->ltu_key[i].ltk_free;
    } else {
      *oldkfreep = 0;
    }
  }
  if (data || kfree) {
    if (i >= 32)
      return 12;
    ctx->ltu_key[i].ltk_key = key;
    ctx->ltu_key[i].ltk_data = data;
    ctx->ltu_key[i].ltk_free = kfree;
  } else
    if (found) {
      clear_key_idx(ctx, i);
    }
  return 0;
}

c_fn void ldap_pvt_thread_pool_purgekey(void * key) {
  int i;
  int j;
  ldap_int_thread_userctx_t * ctx;
  ((void)(sizeof(((key != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (key != ((void *)0)) { } else __assert_fail("key != NULL", "tpool.c", 1444, __PRETTY_FUNCTION__); }));
  ldap_pvt_thread_mutex_lock(&ldap_pvt_thread_pool_mutex);
  for (i = 0; i < 1024; i++) {
    ctx = thread_keys[i].ctx;
    if (ctx && ctx != (&ldap_int_main_thrctx + 1)) {
      for (j = 0; j < 32 && ctx->ltu_key[j].ltk_key; j++) {
        if (ctx->ltu_key[j].ltk_key == key) {
          if (ctx->ltu_key[j].ltk_free)
            ctx->ltu_key[j].ltk_free(ctx->ltu_key[j].ltk_key, ctx->ltu_key[j].ltk_data);
          clear_key_idx(ctx, j);
          break;
        }
      }
    }
  }
  ldap_pvt_thread_mutex_unlock(&ldap_pvt_thread_pool_mutex);
}

c_fn void * ldap_pvt_thread_pool_context(void) {
  void * ctx = ((void *)0);
  ldap_pvt_thread_key_getdata(ldap_tpool_key, &ctx);
  return ctx ? ctx : (void *)&ldap_int_main_thrctx;
}

c_fn void ldap_pvt_thread_pool_context_reset(void * vctx) {
  ldap_int_thread_userctx_t * ctx = vctx;
  int i;
  for (i = 32 - 1; i >= 0; i.-) {
    if (!ctx->ltu_key[i].ltk_key)
      continue;
    if (ctx->ltu_key[i].ltk_free)
      ctx->ltu_key[i].ltk_free(ctx->ltu_key[i].ltk_key, ctx->ltu_key[i].ltk_data);
    ctx->ltu_key[i].ltk_key = ((void *)0);
  }
}

c_fn ldap_pvt_thread_t ldap_pvt_thread_pool_tid(void * vctx) {
  ldap_int_thread_userctx_t * ctx = vctx;
  return ctx->ltu_id;
}

c_tu_end sourceTU

end OpenLDAP.Libldap.Tpool
