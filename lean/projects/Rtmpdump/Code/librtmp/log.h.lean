import C99.DSL

/-! Header ABI for `librtmp/log.c` (from `librtmp/log.h` and standard C headers).
Copyright (C) 2008-2009 Andrej Stepanchuk, 2009-2010 Howard Chu.
Licensed under the GNU Lesser General Public License v2.1+ (`patches/RTMPDUMP-LICENSE`). -/

namespace Rtmpdump.Log

open C99 Machine

c_header_begin logABI "librtmp/log.h"

c_typedef unsigned char uint8_t;
c_typedef unsigned long size_t;
c_fwd struct _IO_FILE;
c_typedef struct _IO_FILE FILE;
c_global extern FILE *stderr;
c_define_const NULL := 0

c_typedef enum {
  RTMP_LOGCRIT = 0,
  RTMP_LOGERROR,
  RTMP_LOGWARNING,
  RTMP_LOGINFO,
  RTMP_LOGDEBUG,
  RTMP_LOGDEBUG2,
  RTMP_LOGALL
} RTMP_LogLevel;

c_proto extern int vsnprintf(char *str, size_t size, const char *format, va_list ap);
c_proto extern char *strstr(const char *haystack, const char *needle);
c_proto extern int putc(int c, FILE *stream);
c_proto extern int fprintf(FILE *stream, const char *format, ...);
c_proto extern int fflush(FILE *stream);
c_proto extern int isprint(int c);
c_proto extern void *memset(void *s, int c, size_t n);

c_header_end logABI

end Rtmpdump.Log
