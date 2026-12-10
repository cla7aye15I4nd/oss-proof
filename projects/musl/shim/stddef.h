#ifndef _SHIM_STDDEF_H
#define _SHIM_STDDEF_H

#include "../../../build/upstream/musl/include/stddef.h"

#undef offsetof
#define offsetof(type, member) __builtin_offsetof(type, member)

#endif
