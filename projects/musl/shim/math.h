#ifndef _SHIM_MATH_H
#define _SHIM_MATH_H

#include "../../../build/upstream/musl/include/math.h"

/* Pure-C IEEE-754 bit patterns for NAN/INFINITY avoiding float division by 0.0
 * (UB rule FLT-2 under `-U__GNUC__` where upstream musl falls back to `0.0f/0.0f`). */
static __inline float __musl_qnanf(void)
{
	union { unsigned __i; float __f; } __u;
	__u.__i = 0x7fc00000U;
	return __u.__f;
}

static __inline float __musl_inff(void)
{
	union { unsigned __i; float __f; } __u;
	__u.__i = 0x7f800000U;
	return __u.__f;
}

#undef NAN
#undef INFINITY
#undef HUGE_VALF
#undef HUGE_VAL
#undef HUGE_VALL
#define NAN       (__musl_qnanf())
#define INFINITY  (__musl_inff())
#define HUGE_VALF INFINITY
#define HUGE_VAL  ((double)INFINITY)
#define HUGE_VALL ((long double)INFINITY)

#endif
