#ifndef _ATOMIC_ARCH_H
#define _ATOMIC_ARCH_H

#include <stdint.h>

extern void abort(void);

#define a_cas a_cas
static inline int a_cas(volatile int *p, int t, int s)
{
	int cur = *p;
	if (cur == t) *p = s;
	return cur;
}

#define a_cas_p a_cas_p
static inline void *a_cas_p(volatile void *p, void *t, void *s)
{
	void *volatile *pp = (void *volatile *)p;
	void *cur = *pp;
	if (cur == t) *pp = s;
	return cur;
}

#define a_swap a_swap
static inline int a_swap(volatile int *p, int v)
{
	int cur = *p;
	*p = v;
	return cur;
}

#define a_fetch_add a_fetch_add
static inline int a_fetch_add(volatile int *p, int v)
{
	int cur = *p;
	*p = (int)((unsigned)cur + (unsigned)v);
	return cur;
}

#define a_barrier a_barrier
static inline void a_barrier(void)
{
}

#define a_spin a_spin
static inline void a_spin(void)
{
}

#define a_crash a_crash
static inline void a_crash(void)
{
	abort();
}

#define a_ctz_64 a_ctz_64
static inline int a_ctz_64(uint64_t x)
{
	return __builtin_ctzll(x);
}

#define a_clz_64 a_clz_64
static inline int a_clz_64(uint64_t x)
{
	return __builtin_clzll(x);
}

#endif
