-- upstream-unit: rtmp librtmp/log.c
import C99.DSL.Code
import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Rtmpdump.Code.librtmp.Log

open C99

c_tu_begin sourceTU "log.c"

c_include "stdarg.h"


c_typedef unsigned long size_t;

c_fwd struct __va_list_tag;

c_typedef unsigned char __uint8_t;

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_fwd struct _IO_FILE;

c_typedef struct _IO_FILE FILE;

c_fwd struct _IO_marker;

c_fwd struct _IO_codecvt;

c_fwd struct _IO_wide_data;

c_typedef void _IO_lock_t;

c_struct _IO_FILE {
  int _flags;
  char * _IO_read_ptr;
  char * _IO_read_end;
  char * _IO_read_base;
  char * _IO_write_base;
  char * _IO_write_ptr;
  char * _IO_write_end;
  char * _IO_buf_base;
  char * _IO_buf_end;
  char * _IO_save_base;
  char * _IO_backup_base;
  char * _IO_save_end;
  struct _IO_marker * _markers;
  struct _IO_FILE * _chain;
  int _fileno;
  int _flags2 : 24;
  char _short_backupbuf[1];
  __off_t _old_offset;
  unsigned short _cur_column;
  signed char _vtable_offset;
  char _shortbuf[1];
  _IO_lock_t * _lock;
  __off64_t _offset;
  struct _IO_codecvt * _codecvt;
  struct _IO_wide_data * _wide_data;
  struct _IO_FILE * _freeres_list;
  void * _freeres_buf;
  struct _IO_FILE * * _prevchain;
  int _mode;
  int _unused3;
  __uint64_t _total_written;
  char _unused2[8];
};

c_global extern FILE * stderr;

c_proto extern int fflush(FILE * __stream);

c_pp "extern int fprintf(FILE *restrict, const char *restrict, ...) __attribute__((nonnull(1)));"
c_proto extern int fprintf(FILE * __stream, const char * __format, ...);

c_pp "extern int vsnprintf(char *restrict, size_t, const char *restrict, __builtin_va_list ) __attribute__((nothrow));"
c_proto extern int vsnprintf(char * __s, size_t __maxlen, const char * __format, va_list __arg);

c_pp "extern int putc(int, FILE *) __attribute__((nonnull(2)));"
c_proto extern int putc(int __c, FILE * __stream);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern char * strstr(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern char * strstr(const char * __haystack, const char * __needle);

c_enum {
  _ISupper = ((0) < 8 ? ((1 << (0)) << 8) : ((1 << (0)) >> 8)),
  _ISlower = ((1) < 8 ? ((1 << (1)) << 8) : ((1 << (1)) >> 8)),
  _ISalpha = ((2) < 8 ? ((1 << (2)) << 8) : ((1 << (2)) >> 8)),
  _ISdigit = ((3) < 8 ? ((1 << (3)) << 8) : ((1 << (3)) >> 8)),
  _ISxdigit = ((4) < 8 ? ((1 << (4)) << 8) : ((1 << (4)) >> 8)),
  _ISspace = ((5) < 8 ? ((1 << (5)) << 8) : ((1 << (5)) >> 8)),
  _ISprint = ((6) < 8 ? ((1 << (6)) << 8) : ((1 << (6)) >> 8)),
  _ISgraph = ((7) < 8 ? ((1 << (7)) << 8) : ((1 << (7)) >> 8)),
  _ISblank = ((8) < 8 ? ((1 << (8)) << 8) : ((1 << (8)) >> 8)),
  _IScntrl = ((9) < 8 ? ((1 << (9)) << 8) : ((1 << (9)) >> 8)),
  _ISpunct = ((10) < 8 ? ((1 << (10)) << 8) : ((1 << (10)) >> 8)),
  _ISalnum = ((11) < 8 ? ((1 << (11)) << 8) : ((1 << (11)) >> 8))
};

c_pp "extern const unsigned short ** __ctype_b_loc(void) __attribute__((nothrow, const));"
c_proto extern const unsigned short * * __ctype_b_loc(void);

c_typedef __uint8_t uint8_t;

c_typedef enum { RTMP_LOGCRIT = 0, RTMP_LOGERROR, RTMP_LOGWARNING, RTMP_LOGINFO, RTMP_LOGDEBUG, RTMP_LOGDEBUG2, RTMP_LOGALL } RTMP_LogLevel;

c_global extern RTMP_LogLevel RTMP_debuglevel;

c_typedef_fn void RTMP_LogCallback(int, const char *, va_list);

c_proto void RTMP_Log(int level, const char * format, ...);

c_global RTMP_LogLevel RTMP_debuglevel = RTMP_LOGERROR;

c_global static int neednl;

c_global static FILE * fmsg;

c_proto static void rtmp_log_default(int arg0, const char * arg1, va_list arg2);

c_global static RTMP_LogCallback * cb = rtmp_log_default;

c_global static const char * levels[6] = { "CRIT", "ERROR", "WARNING", "INFO", "DEBUG", "DEBUG2" };

#[unproved]
c_fn static void rtmp_log_default(int level, const char * format, va_list vl) {
  char str[2048] = "";
  vsnprintf(str, 2048 - 1, format, vl);
  if (RTMP_debuglevel < RTMP_LOGALL && strstr(str, "no-name") != ((void *)0))
    return;
  if (!fmsg)
    fmsg = stderr;
  if (level <= RTMP_debuglevel) {
    if (neednl) {
      putc('\x0a', fmsg);
      neednl = 0;
    }
    fprintf(fmsg, "%s: %s\x0a", levels[level], str);
  }
}

abbrev «rtmp_log_default» := sourceTU_fn_rtmp_log_default

#[unproved]
c_fn void RTMP_LogSetOutput(FILE * file) {
  fmsg = file;
}

abbrev «RTMP_LogSetOutput» := sourceTU_fn_RTMP_LogSetOutput

#[unproved]
c_fn void RTMP_LogSetLevel(RTMP_LogLevel level) {
  RTMP_debuglevel = level;
}

abbrev «RTMP_LogSetLevel» := sourceTU_fn_RTMP_LogSetLevel

#[unproved]
c_fn void RTMP_LogSetCallback(RTMP_LogCallback * cbp) {
  cb = cbp;
}

abbrev «RTMP_LogSetCallback» := sourceTU_fn_RTMP_LogSetCallback

#[unproved]
c_fn RTMP_LogLevel RTMP_LogGetLevel(void) {
  return RTMP_debuglevel;
}

abbrev «RTMP_LogGetLevel» := sourceTU_fn_RTMP_LogGetLevel

#[unproved]
c_fn void RTMP_Log(int level, const char * format, ...) {
  va_list args;
  if (level > RTMP_debuglevel)
    return;
  __builtin_va_start(args, format);
  cb(level, format, args);
  __builtin_va_end(args);
}

abbrev «RTMP_Log» := sourceTU_fn_RTMP_Log

c_global static const char hexdig[17] = "0123456789abcdef";

#[unproved]
c_fn void RTMP_LogHex(int level, const uint8_t * data, unsigned long len) {
  unsigned long i;
  char line[50];
  char * ptr;
  if (level > RTMP_debuglevel)
    return;
  ptr = line;
  for (i = 0; i < len; i++) {
    *ptr++ = hexdig[15 & (data[i] >> 4)];
    *ptr++ = hexdig[15 & data[i]];
    if ((i & 15) == 15) {
      *ptr = '\x00';
      ptr = line;
      RTMP_Log(level, "%s", line);
    } else {
      *ptr++ = ' ';
    }
  }
  if (i & 15) {
    *ptr = '\x00';
    RTMP_Log(level, "%s", line);
  }
}

abbrev «RTMP_LogHex» := sourceTU_fn_RTMP_LogHex

#[unproved]
c_fn void RTMP_LogHexString(int level, const uint8_t * data, unsigned long len) {
  char line[80];
  unsigned long i;
  if (!data || level > RTMP_debuglevel)
    return;
  line[0] = '\x00';
  for (i = 0; i < len; i++) {
    int n = i % 16;
    unsigned int off;
    if (!n) {
      if (i)
        RTMP_Log(level, "%s", line);
      memset(line, ' ', (sizeof((line))) - 2);
      line[(sizeof((line))) - 2] = '\x00';
      off = i % 65535U;
      line[2] = hexdig[15 & (off >> 12)];
      line[3] = hexdig[15 & (off >> 8)];
      line[4] = hexdig[15 & (off >> 4)];
      line[5] = hexdig[15 & off];
      line[6] = ':';
    }
    off = 9 + n * 3 + ((n >= 8) ? 1 : 0);
    line[off] = hexdig[15 & (data[i] >> 4)];
    line[off + 1] = hexdig[15 & data[i]];
    off = 60 + n + ((n >= 8) ? 1 : 0);
    if (((*__ctype_b_loc())[(int)((data[i]))] & (unsigned short)_ISprint)) {
      line[60 + n] = data[i];
    } else {
      line[60 + n] = '.';
    }
  }
  RTMP_Log(level, "%s", line);
}

abbrev «RTMP_LogHexString» := sourceTU_fn_RTMP_LogHexString

#[unproved]
c_fn void RTMP_LogPrintf(const char * format, ...) {
  char str[2048] = "";
  int len;
  va_list args;
  __builtin_va_start(args, format);
  len = vsnprintf(str, 2048 - 1, format, args);
  __builtin_va_end(args);
  if (RTMP_debuglevel == RTMP_LOGCRIT)
    return;
  if (!fmsg)
    fmsg = stderr;
  if (neednl) {
    putc('\x0a', fmsg);
    neednl = 0;
  }
  if (len > 2048 - 1)
    len = 2048 - 1;
  fprintf(fmsg, "%s", str);
  if (str[len - 1] == '\x0a')
    fflush(fmsg);
}

abbrev «RTMP_LogPrintf» := sourceTU_fn_RTMP_LogPrintf

#[unproved]
c_fn void RTMP_LogStatus(const char * format, ...) {
  char str[2048] = "";
  va_list args;
  __builtin_va_start(args, format);
  vsnprintf(str, 2048 - 1, format, args);
  __builtin_va_end(args);
  if (RTMP_debuglevel == RTMP_LOGCRIT)
    return;
  if (!fmsg)
    fmsg = stderr;
  fprintf(fmsg, "%s", str);
  fflush(fmsg);
  neednl = 1;
}

abbrev «RTMP_LogStatus» := sourceTU_fn_RTMP_LogStatus

c_tu_end sourceTU

end Rtmpdump.Code.librtmp.Log
