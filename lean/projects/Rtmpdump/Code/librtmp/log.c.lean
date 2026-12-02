import Rtmpdump.Code.librtmp.«log.h»

/-! `librtmp/log.c` — logging subsystem of `librtmp` (rtmpdump).
Copyright (C) 2008-2009 Andrej Stepanchuk, 2009-2010 Howard Chu.
Licensed under the GNU Lesser General Public License v2.1+ (`patches/RTMPDUMP-LICENSE`). -/

namespace Rtmpdump.Log

open C99 Machine

c_spec_lib C99.Spec

c_tu_begin logTU "librtmp/log.c"
c_include "stdio.h"
c_include "stdarg.h"
c_include "string.h"
c_include "assert.h"
c_include "ctype.h"
c_include_local "rtmp_sys.h"
c_include_local "log.h"

c_pp "#define MAX_PRINT_LEN 2048"
c_define_const MAX_PRINT_LEN := 2048

c_global RTMP_LogLevel RTMP_debuglevel = RTMP_LOGERROR;
c_global static int neednl;
c_global static FILE *fmsg;

c_proto static void rtmp_log_default(int level, const char *format, va_list vl);
c_global static void (*cb)(int level, const char *fmt, va_list) = rtmp_log_default;

c_global static const char *levels[] = {
  "CRIT", "ERROR", "WARNING", "INFO",
  "DEBUG", "DEBUG2"
};

c_fn static void rtmp_log_default(int level, const char *format, va_list vl)
{
  char str[MAX_PRINT_LEN] = "";

  vsnprintf(str, MAX_PRINT_LEN - 1, format, vl);

  if (RTMP_debuglevel < RTMP_LOGALL && strstr(str, "no-name") != NULL)
    return;

  if (!fmsg)
    fmsg = stderr;

  if (level <= RTMP_debuglevel) {
    if (neednl) {
      putc('\n', fmsg);
      neednl = 0;
    }
    fprintf(fmsg, "%s: %s\n",
      (level >= 0 && level < (int)(sizeof(levels) / sizeof(levels[0]))) ? levels[level] : "UNKNOWN",
      str);
  }
}

c_fn void RTMP_LogSetOutput(FILE *file)
  requires true;
  ensures true;
{
  fmsg = file;
}

c_fn void RTMP_LogSetLevel(RTMP_LogLevel level)
  requires true;
  ensures true;
{
  RTMP_debuglevel = level;
}

c_fn void RTMP_LogSetCallback(void (*cbp)(int level, const char *fmt, va_list))
  requires true;
  ensures true;
{
  cb = cbp;
}

c_fn RTMP_LogLevel RTMP_LogGetLevel(void)
  requires true;
  ensures true;
{
  return RTMP_debuglevel;
}

c_fn void RTMP_Log(int level, const char *format, ...)
{
  va_list args;

  if (level > RTMP_debuglevel || !cb)
    return;

  va_start(args, format);
  cb(level, format, args);
  va_end(args);
}

c_global static const char hexdig[] = "0123456789abcdef";

c_fn void RTMP_LogHex(int level, const uint8_t *data, unsigned long len)
{
  unsigned long i;
  char line[50], *ptr;

  if (level > RTMP_debuglevel || !cb)
    return;

  ptr = line;

  for (i = 0; i < len; i++) {
    *ptr++ = hexdig[0x0f & (data[i] >> 4)];
    *ptr++ = hexdig[0x0f & data[i]];
    if ((i & 0x0f) == 0x0f) {
      *ptr = 0;
      ptr = line;
      RTMP_Log(level, "%s", line);
    } else {
      *ptr++ = ' ';
    }
  }
  if (i & 0x0f) {
    *ptr = 0;
    RTMP_Log(level, "%s", line);
  }
}

c_pp "#define BP_OFFSET 9"
c_pp "#define BP_GRAPH 60"
c_pp "#define BP_LEN 80"
c_define_const BP_OFFSET := 9
c_define_const BP_GRAPH := 60
c_define_const BP_LEN := 80

c_fn void RTMP_LogHexString(int level, const uint8_t *data, unsigned long len)
{
  char line[BP_LEN];
  unsigned long i;

  if (!data || level > RTMP_debuglevel)
    return;

  line[0] = 0;

  for (i = 0; i < len; i++) {
    int n = i % 16;
    unsigned off;

    if (!n) {
      if (i)
        RTMP_Log(level, "%s", line);
      memset(line, ' ', sizeof(line) - 2);
      line[sizeof(line) - 2] = 0;

      off = i % 0x0ffffU;

      line[2] = hexdig[0x0f & (off >> 12)];
      line[3] = hexdig[0x0f & (off >> 8)];
      line[4] = hexdig[0x0f & (off >> 4)];
      line[5] = hexdig[0x0f & off];
      line[6] = ':';
    }

    off = BP_OFFSET + n * 3 + ((n >= 8) ? 1 : 0);
    line[off] = hexdig[0x0f & (data[i] >> 4)];
    line[off + 1] = hexdig[0x0f & data[i]];

    off = BP_GRAPH + n + ((n >= 8) ? 1 : 0);

    if (isprint(data[i])) {
      line[BP_GRAPH + n] = data[i];
    } else {
      line[BP_GRAPH + n] = '.';
    }
  }

  RTMP_Log(level, "%s", line);
}

c_fn void RTMP_LogPrintf(const char *format, ...)
{
  char str[MAX_PRINT_LEN] = "";
  int len;
  va_list args;
  va_start(args, format);
  len = vsnprintf(str, MAX_PRINT_LEN - 1, format, args);
  va_end(args);

  if (RTMP_debuglevel == RTMP_LOGCRIT)
    return;

  if (!fmsg)
    fmsg = stderr;

  if (neednl) {
    putc('\n', fmsg);
    neednl = 0;
  }

  if (len > MAX_PRINT_LEN - 1)
    len = MAX_PRINT_LEN - 1;
  fprintf(fmsg, "%s", str);
  if (len > 0 && str[len - 1] == '\n')
    fflush(fmsg);
}

c_fn void RTMP_LogStatus(const char *format, ...)
{
  char str[MAX_PRINT_LEN] = "";
  va_list args;
  va_start(args, format);
  vsnprintf(str, MAX_PRINT_LEN - 1, format, args);
  va_end(args);

  if (RTMP_debuglevel == RTMP_LOGCRIT)
    return;

  if (!fmsg)
    fmsg = stderr;

  fprintf(fmsg, "%s", str);
  fflush(fmsg);
  neednl = 1;
}

c_tu_end logTU

end Rtmpdump.Log
