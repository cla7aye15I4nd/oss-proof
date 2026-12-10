#ifndef _SHIM_STDIO_H
#define _SHIM_STDIO_H

#include "../../../build/upstream/musl/include/stdio.h"

/* Match glibc's 4096-byte pipe buffering for `stdout` and buffered `FILE*` streams. */
#undef BUFSIZ
#define BUFSIZ 4096

#endif
