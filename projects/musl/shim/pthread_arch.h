#ifndef _PTHREAD_ARCH_H
#define _PTHREAD_ARCH_H

#include <stdint.h>

static inline uintptr_t __get_tp(void)
{
	return 0;
}

#define MC_PC gregs[REG_RIP]

#endif
