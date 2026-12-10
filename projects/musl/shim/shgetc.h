#ifndef _SHIM_SHGETC_H
#define _SHIM_SHGETC_H

#include "stdio_impl.h"

hidden void __shlim(FILE *, off_t);
hidden int __shgetc(FILE *);

#define shcnt(f) ((f)->shcnt + ((f)->rpos - (f)->buf))
#define shlim(f, lim) __shlim((f), (lim))
#define shgetc(f) (((f)->rpos != (f)->shend) ? *(f)->rpos++ : __shgetc(f))
#define shunget(f) ((f)->shlim >= 0 ? (void)(f)->rpos-- : (void)0)

/* Block-provenance-safe string pseudo-FILE: `rend = NULL` is guaranteed unequal
 * to any valid non-null `rpos` pointer without forging `(void *)-1`. */
#define sh_fromstring(f, s) \
	((f)->buf = (f)->rpos = (void *)(s), (f)->rend = 0)

#endif
