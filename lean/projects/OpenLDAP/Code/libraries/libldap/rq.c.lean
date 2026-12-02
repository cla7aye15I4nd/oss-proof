import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Libldap.Rq

open C99

c_tu_begin sourceTU "libraries/libldap/rq.c"

c_typedef long __time_t;

c_typedef long __suseconds_t;

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_typedef __time_t time_t;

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

c_pp "extern time_t time(time_t *) __attribute__((nothrow));"
c_proto extern time_t time(time_t * __timer);

c_typedef unsigned long ber_len_t;

c_proto extern void * ber_memcalloc_x(ber_len_t n, ber_len_t s, void * ctx);

c_proto extern void ber_memfree_x(void * p, void * ctx);

c_typedef pthread_mutex_t ldap_int_thread_mutex_t;

c_typedef ldap_int_thread_mutex_t ldap_pvt_thread_mutex_t;

c_proto extern int ldap_pvt_thread_mutex_lock(ldap_pvt_thread_mutex_t * mutex);

c_proto extern int ldap_pvt_thread_mutex_unlock(ldap_pvt_thread_mutex_t * mutex);

c_typedef_fn void * ldap_pvt_thread_start_t(void *, void *);

c_fwd struct runqueue_s;

c_typedef_fn void ldap_pvt_rq_notify_cb(struct runqueue_s *);

c_struct re_s {
  struct timeval next_sched;
  struct timeval interval;
  struct {
    struct re_s * stqe_next;
  } tnext;
  struct {
    struct re_s * stqe_next;
  } rnext;
  ldap_pvt_thread_start_t * routine;
  void * arg;
  char * tname;
  char * tspec;
  void * pool_cookie;
};

c_fwd struct l;

c_fwd struct rl;

c_struct l {
  struct re_s * stqh_first;
  struct re_s * * stqh_last;
};

c_struct rl {
  struct re_s * stqh_first;
  struct re_s * * stqh_last;
};

c_struct runqueue_s {
  struct l task_list;
  struct rl run_list;
  ldap_pvt_thread_mutex_t rq_mutex;
  ldap_pvt_rq_notify_cb * rq_notify_cb;
};

c_proto extern struct re_s * ldap_pvt_runqueue_insert(struct runqueue_s * rq, time_t interval, ldap_pvt_thread_start_t * routine, void * arg, char * tname, char * tspec);

c_proto extern struct re_s * ldap_pvt_runqueue_find(struct runqueue_s * rq, ldap_pvt_thread_start_t * routine, void * arg);

c_proto extern void ldap_pvt_runqueue_remove(struct runqueue_s * rq, struct re_s * entry);

c_proto extern struct re_s * ldap_pvt_runqueue_next_sched(struct runqueue_s * rq, struct timeval * next_run);

c_proto extern void ldap_pvt_runqueue_runtask(struct runqueue_s * rq, struct re_s * entry);

c_proto extern void ldap_pvt_runqueue_stoptask(struct runqueue_s * rq, struct re_s * entry);

c_proto extern int ldap_pvt_runqueue_isrunning(struct runqueue_s * rq, struct re_s * entry);

c_proto extern void ldap_pvt_runqueue_resched(struct runqueue_s * rq, struct re_s * entry, int defer);

c_proto extern int ldap_pvt_runqueue_persistent_backload(struct runqueue_s * rq);

c_fn struct re_s * ldap_pvt_runqueue_insert(struct runqueue_s * rq, time_t interval, ldap_pvt_thread_start_t * routine, void * arg, char * tname, char * tspec) {
  struct re_s * entry;
  entry = (struct re_s *)(ber_memcalloc_x((1), ((sizeof(struct re_s))), ((void *)0)));
  if (entry) {
    entry->interval.tv_sec = interval;
    entry->interval.tv_usec = 0;
    entry->next_sched.tv_sec = time(((void *)0));
    entry->next_sched.tv_usec = 0;
    entry->routine = routine;
    entry->arg = arg;
    entry->tname = tname;
    entry->tspec = tspec;
    do {
      if (((entry)->tnext.stqe_next = (&rq->task_list)->stqh_first) == ((void *)0))
        (&rq->task_list)->stqh_last = &(entry)->tnext.stqe_next;
      (&rq->task_list)->stqh_first = (entry);
    } while (0);
    if (rq->rq_notify_cb) {
      rq->rq_notify_cb(rq);
    }
  }
  return entry;
}

c_fn struct re_s * ldap_pvt_runqueue_find(struct runqueue_s * rq, ldap_pvt_thread_start_t * routine, void * arg) {
  struct re_s * e;
  for ((e) = (&rq->task_list)->stqh_first; (e); (e) = (e)->tnext.stqe_next) {
    if (e->routine == routine && e->arg == arg)
      return e;
  }
  return ((void *)0);
}

c_fn void ldap_pvt_runqueue_remove(struct runqueue_s * rq, struct re_s * entry) {
  struct re_s * e;
  for ((e) = (&rq->task_list)->stqh_first; (e); (e) = (e)->tnext.stqe_next) {
    if (e == entry)
      break;
  }
  ((void)(sizeof(((e == entry) ? 1 : 0))), __c_stmt_expr({ if (e == entry) { } else __assert_fail("e == entry", "rq.c", 98, __PRETTY_FUNCTION__); }));
  do {
    if ((&rq->task_list)->stqh_first == (entry)) {
      do {
        if (((&rq->task_list)->stqh_first = (&rq->task_list)->stqh_first->tnext.stqe_next) == ((void *)0))
          (&rq->task_list)->stqh_last = &(&rq->task_list)->stqh_first;
      } while (0);
    } else {
      struct re_s * curelm = (&rq->task_list)->stqh_first;
      while (curelm->tnext.stqe_next != (entry))
        curelm = curelm->tnext.stqe_next;
      if ((curelm->tnext.stqe_next = curelm->tnext.stqe_next->tnext.stqe_next) == ((void *)0))
        (&rq->task_list)->stqh_last = &(curelm)->tnext.stqe_next;
    }
  } while (0);
  if (rq->rq_notify_cb) {
    rq->rq_notify_cb(rq);
  }
  (ber_memfree_x((entry), ((void *)0)));
}

c_fn struct re_s * ldap_pvt_runqueue_next_sched(struct runqueue_s * rq, struct timeval * next_run) {
  struct re_s * entry;
  entry = ((&rq->task_list)->stqh_first);
  if (entry == ((void *)0) || entry->next_sched.tv_sec == 0) {
    return ((void *)0);
  } else {
    *next_run = entry->next_sched;
    return entry;
  }
}

c_fn void ldap_pvt_runqueue_runtask(struct runqueue_s * rq, struct re_s * entry) {
  do {
    (entry)->rnext.stqe_next = ((void *)0);
    *(&rq->run_list)->stqh_last = (entry);
    (&rq->run_list)->stqh_last = &(entry)->rnext.stqe_next;
  } while (0);
  if (rq->rq_notify_cb) {
    rq->rq_notify_cb(rq);
  }
}

c_fn void ldap_pvt_runqueue_stoptask(struct runqueue_s * rq, struct re_s * entry) {
  do {
    if ((&rq->run_list)->stqh_first == (entry)) {
      do {
        if (((&rq->run_list)->stqh_first = (&rq->run_list)->stqh_first->rnext.stqe_next) == ((void *)0))
          (&rq->run_list)->stqh_last = &(&rq->run_list)->stqh_first;
      } while (0);
    } else {
      struct re_s * curelm = (&rq->run_list)->stqh_first;
      while (curelm->rnext.stqe_next != (entry))
        curelm = curelm->rnext.stqe_next;
      if ((curelm->rnext.stqe_next = curelm->rnext.stqe_next->rnext.stqe_next) == ((void *)0))
        (&rq->run_list)->stqh_last = &(curelm)->rnext.stqe_next;
    }
  } while (0);
  if (rq->rq_notify_cb) {
    rq->rq_notify_cb(rq);
  }
}

c_fn int ldap_pvt_runqueue_isrunning(struct runqueue_s * rq, struct re_s * entry) {
  struct re_s * e;
  for ((e) = (&rq->run_list)->stqh_first; (e); (e) = (e)->rnext.stqe_next) {
    if (e == entry) {
      return 1;
    }
  }
  return 0;
}

c_fn void ldap_pvt_runqueue_resched(struct runqueue_s * rq, struct re_s * entry, int defer) {
  struct re_s * prev;
  struct re_s * e;
  for ((e) = (&rq->task_list)->stqh_first; (e); (e) = (e)->tnext.stqe_next) {
    if (e == entry)
      break;
  }
  ((void)(sizeof(((e == entry) ? 1 : 0))), __c_stmt_expr({ if (e == entry) { } else __assert_fail("e == entry", "rq.c", 180, __PRETTY_FUNCTION__); }));
  do {
    if ((&rq->task_list)->stqh_first == (entry)) {
      do {
        if (((&rq->task_list)->stqh_first = (&rq->task_list)->stqh_first->tnext.stqe_next) == ((void *)0))
          (&rq->task_list)->stqh_last = &(&rq->task_list)->stqh_first;
      } while (0);
    } else {
      struct re_s * curelm = (&rq->task_list)->stqh_first;
      while (curelm->tnext.stqe_next != (entry))
        curelm = curelm->tnext.stqe_next;
      if ((curelm->tnext.stqe_next = curelm->tnext.stqe_next->tnext.stqe_next) == ((void *)0))
        (&rq->task_list)->stqh_last = &(curelm)->tnext.stqe_next;
    }
  } while (0);
  if (!defer) {
    entry->next_sched.tv_sec = time(((void *)0)) + entry->interval.tv_sec;
  } else {
    entry->next_sched.tv_sec = 0;
  }
  if ((&rq->task_list)->stqh_first == ((void *)0)) {
    do {
      if (((entry)->tnext.stqe_next = (&rq->task_list)->stqh_first) == ((void *)0))
        (&rq->task_list)->stqh_last = &(entry)->tnext.stqe_next;
      (&rq->task_list)->stqh_first = (entry);
    } while (0);
  } else
    if (entry->next_sched.tv_sec == 0) {
      do {
        (entry)->tnext.stqe_next = ((void *)0);
        *(&rq->task_list)->stqh_last = (entry);
        (&rq->task_list)->stqh_last = &(entry)->tnext.stqe_next;
      } while (0);
    } else {
      prev = ((void *)0);
      for ((e) = (&rq->task_list)->stqh_first; (e); (e) = (e)->tnext.stqe_next) {
        if (e->next_sched.tv_sec == 0) {
          if (prev == ((void *)0)) {
            do {
              if (((entry)->tnext.stqe_next = (&rq->task_list)->stqh_first) == ((void *)0))
                (&rq->task_list)->stqh_last = &(entry)->tnext.stqe_next;
              (&rq->task_list)->stqh_first = (entry);
            } while (0);
          } else {
            do {
              if (((entry)->tnext.stqe_next = (prev)->tnext.stqe_next) == ((void *)0))
                (&rq->task_list)->stqh_last = &(entry)->tnext.stqe_next;
              (prev)->tnext.stqe_next = (entry);
            } while (0);
          }
          goto done;
        } else
          if (e->next_sched.tv_sec > entry->next_sched.tv_sec) {
            if (prev == ((void *)0)) {
              do {
                if (((entry)->tnext.stqe_next = (&rq->task_list)->stqh_first) == ((void *)0))
                  (&rq->task_list)->stqh_last = &(entry)->tnext.stqe_next;
                (&rq->task_list)->stqh_first = (entry);
              } while (0);
            } else {
              do {
                if (((entry)->tnext.stqe_next = (prev)->tnext.stqe_next) == ((void *)0))
                  (&rq->task_list)->stqh_last = &(entry)->tnext.stqe_next;
                (prev)->tnext.stqe_next = (entry);
              } while (0);
            }
            goto done;
          }
        prev = e;
      }
      do {
        (entry)->tnext.stqe_next = ((void *)0);
        *(&rq->task_list)->stqh_last = (entry);
        (&rq->task_list)->stqh_last = &(entry)->tnext.stqe_next;
      } while (0);
    }
  done:
  if (rq->rq_notify_cb) {
    rq->rq_notify_cb(rq);
  }
}

c_fn int ldap_pvt_runqueue_persistent_backload(struct runqueue_s * rq) {
  struct re_s * e;
  int count = 0;
  ldap_pvt_thread_mutex_lock(&rq->rq_mutex);
  if (!((&rq->task_list)->stqh_first == ((void *)0))) {
    for ((e) = (&rq->task_list)->stqh_first; (e); (e) = (e)->tnext.stqe_next) {
      if (e->next_sched.tv_sec == 0)
        count++;
    }
  }
  ldap_pvt_thread_mutex_unlock(&rq->rq_mutex);
  return count;
}

c_tu_end sourceTU

end OpenLDAP.Libldap.Rq
