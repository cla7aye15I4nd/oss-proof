#ifndef _SHIM_SIGNAL_H
#define _SHIM_SIGNAL_H

#include "../../../build/upstream/musl/include/signal.h"

/* Align musl `sigset_t.__bits` with glibc `struct __sigset_t.__val`. */
#define __bits __val

#endif
