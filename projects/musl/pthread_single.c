/* Single-threaded POSIX `pthread_*` (0 TCB, runs on `Semantics.step`) for the
 * functions whose type names a thread type. Those types differ between the C
 * libraries a program can be translated against: musl has `struct`s and a pointer
 * `pthread_t`, glibc `union`s and an integer `pthread_t`; and a call through a
 * function type that is not the definition's is undefined. The file is therefore
 * compiled once per ABI:
 *   - projects/musl/musl.cfg, with musl's own <pthread.h>          -> `Musl.All`
 *   - projects/musl/musl-glibc.cfg, with `-DPTHREAD_GLIBC_ABI`      -> `Musl.Glibc`
 * One thread only: a lock is a counter, a condition variable never has a waiter
 * to wake, and `pthread_create` fails with `EAGAIN`. The functions with the same
 * type in both libraries (`pthread_once`, keys, `pthread_exit`) are in
 * posix_userspace.c. */

#include <errno.h>
#include <stddef.h>
#include <time.h>

#ifdef PTHREAD_GLIBC_ABI
/* Tags and sizes of glibc's x86-64 <bits/pthreadtypes.h>. */
typedef unsigned long pthread_t;
typedef union { int __i[1]; } pthread_mutexattr_t;
typedef union { int __i[10]; } pthread_mutex_t;
typedef union { int __i[2]; } pthread_rwlockattr_t;
typedef union { int __i[14]; } pthread_rwlock_t;
typedef union { int __i[1]; } pthread_condattr_t;
typedef union { int __i[12]; } pthread_cond_t;
typedef union { unsigned long __s[7]; } pthread_attr_t;
#define PTHREAD_SINGLE_SELF 1UL
#else
#include <pthread.h>
static char g_self_thread;
#define PTHREAD_SINGLE_SELF ((pthread_t)(void *)&g_self_thread)
#endif

int pthread_mutexattr_init(pthread_mutexattr_t *attr)
{
	*(int *)(void *)attr = 0;
	return 0;
}

int pthread_mutexattr_destroy(pthread_mutexattr_t *attr)
{
	*(int *)(void *)attr = 0;
	return 0;
}

int pthread_mutexattr_settype(pthread_mutexattr_t *attr, int type)
{
	*(int *)(void *)attr = type;
	return 0;
}

int pthread_mutex_init(pthread_mutex_t *mutex, const pthread_mutexattr_t *attr)
{
	int *m = (int *)(void *)mutex;
	int kind = attr ? *(const int *)(const void *)attr : 0;
	m[0] = 0;
	m[4] = kind;
	return 0;
}

int pthread_mutex_destroy(pthread_mutex_t *mutex)
{
	int *m = (int *)(void *)mutex;
	m[0] = 0;
	m[4] = 0;
	return 0;
}

int pthread_mutex_lock(pthread_mutex_t *mutex)
{
	int *m = (int *)(void *)mutex;
	m[0] = m[0] + 1;
	return 0;
}

int pthread_mutex_trylock(pthread_mutex_t *mutex)
{
	int *m = (int *)(void *)mutex;
	if (m[0] > 0 && m[4] != 1)
		return EBUSY;
	m[0] = m[0] + 1;
	return 0;
}

int pthread_mutex_unlock(pthread_mutex_t *mutex)
{
	int *m = (int *)(void *)mutex;
	if (m[0] > 0)
		m[0] = m[0] - 1;
	return 0;
}

int pthread_rwlock_init(pthread_rwlock_t *rwlock, const pthread_rwlockattr_t *attr)
{
	int *r = (int *)(void *)rwlock;
	if (attr)
		(void)*(const volatile unsigned char *)(const void *)attr;
	r[0] = 0;
	r[1] = 0;
	return 0;
}

int pthread_rwlock_destroy(pthread_rwlock_t *rwlock)
{
	int *r = (int *)(void *)rwlock;
	r[0] = 0;
	r[1] = 0;
	return 0;
}

int pthread_rwlock_rdlock(pthread_rwlock_t *rwlock)
{
	int *r = (int *)(void *)rwlock;
	r[0] = r[0] + 1;
	return 0;
}

int pthread_rwlock_tryrdlock(pthread_rwlock_t *rwlock)
{
	int *r = (int *)(void *)rwlock;
	if (r[1] > 0)
		return EBUSY;
	r[0] = r[0] + 1;
	return 0;
}

int pthread_rwlock_wrlock(pthread_rwlock_t *rwlock)
{
	int *r = (int *)(void *)rwlock;
	r[1] = r[1] + 1;
	return 0;
}

int pthread_rwlock_trywrlock(pthread_rwlock_t *rwlock)
{
	int *r = (int *)(void *)rwlock;
	if (r[0] > 0 || r[1] > 0)
		return EBUSY;
	r[1] = 1;
	return 0;
}

int pthread_rwlock_unlock(pthread_rwlock_t *rwlock)
{
	int *r = (int *)(void *)rwlock;
	if (r[1] > 0)
		r[1] = r[1] - 1;
	else if (r[0] > 0)
		r[0] = r[0] - 1;
	return 0;
}

int pthread_cond_init(pthread_cond_t *cond, const pthread_condattr_t *attr)
{
	if (attr)
		(void)*(const volatile unsigned char *)(const void *)attr;
	*(unsigned char *)(void *)cond = 0;
	return 0;
}

int pthread_cond_destroy(pthread_cond_t *cond)
{
	*(unsigned char *)(void *)cond = 0;
	return 0;
}

int pthread_cond_signal(pthread_cond_t *cond)
{
	*(unsigned char *)(void *)cond = 0;
	return 0;
}

int pthread_cond_broadcast(pthread_cond_t *cond)
{
	*(unsigned char *)(void *)cond = 0;
	return 0;
}

int pthread_cond_wait(pthread_cond_t *cond, pthread_mutex_t *mutex)
{
	*(unsigned char *)(void *)cond = 0;
	(void)*(volatile unsigned char *)(void *)mutex;
	return 0;
}

int pthread_cond_timedwait(pthread_cond_t *cond, pthread_mutex_t *mutex,
			   const struct timespec *abstime)
{
	*(unsigned char *)(void *)cond = 0;
	(void)*(volatile unsigned char *)(void *)mutex;
	(void)*(const volatile time_t *)&abstime->tv_sec;
	(void)*(const volatile long *)&abstime->tv_nsec;
	return ETIMEDOUT;
}

int pthread_attr_init(pthread_attr_t *attr)
{
	*(unsigned char *)(void *)attr = 0;
	return 0;
}

int pthread_attr_destroy(pthread_attr_t *attr)
{
	*(unsigned char *)(void *)attr = 0;
	return 0;
}

int pthread_attr_setdetachstate(pthread_attr_t *attr, int detachstate)
{
	(void)detachstate;
	*(unsigned char *)(void *)attr = 0;
	return 0;
}

int pthread_attr_setguardsize(pthread_attr_t *attr, size_t guardsize)
{
	(void)guardsize;
	*(unsigned char *)(void *)attr = 0;
	return 0;
}

int pthread_attr_setstacksize(pthread_attr_t *attr, size_t stacksize)
{
	(void)stacksize;
	*(unsigned char *)(void *)attr = 0;
	return 0;
}

pthread_t pthread_self(void)
{
	return PTHREAD_SINGLE_SELF;
}

int (pthread_equal)(pthread_t t1, pthread_t t2)
{
	return t1 == t2;
}

int pthread_create(pthread_t *thread, const pthread_attr_t *attr,
		   void *(*start_routine)(void *), void *arg)
{
	(void)start_routine;
	(void)arg;
	if (attr)
		(void)*(const volatile unsigned char *)(const void *)attr;
	*thread = 0;
	return EAGAIN;
}

int pthread_detach(pthread_t thread)
{
	(void)thread;
	return ESRCH;
}

int pthread_join(pthread_t thread, void **retval)
{
	(void)thread;
	if (retval)
		*retval = NULL;
	return ESRCH;
}

int pthread_kill(pthread_t thread, int sig)
{
	(void)thread;
	(void)sig;
	return ESRCH;
}
