#ifndef _SHIM_ERRNO_H
#define _SHIM_ERRNO_H

#include "../../../build/upstream/musl/include/errno.h"

#define ___errno_location __errno_location

#endif
