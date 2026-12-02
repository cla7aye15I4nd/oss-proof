import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnistdio.UlcFprintf

open C99

c_tu_begin sourceTU "lib/unistdio/ulc-fprintf.c"

c_include "stdarg.h"


c_typedef unsigned long size_t;

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_fwd struct __va_list_tag;

c_fwd struct _IO_FILE;

c_fwd struct _IO_FILE;

c_typedef struct _IO_FILE FILE;

c_fwd struct _IO_FILE;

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

c_pp "extern unsigned long fwrite(const void *restrict, size_t, size_t, FILE *restrict) __attribute__((nonnull(4)));"
c_proto extern unsigned long fwrite(const void * __ptr, size_t __size, size_t __n, FILE * __s);

c_proto extern char * ulc_vasnprintf(char * resultbuf, size_t * lengthp, const char * format, va_list ap);

c_proto extern int ulc_fprintf(FILE * stream, const char * format, ...);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_proto extern void libunistring_fseterr(FILE * fp);

c_fn int ulc_fprintf(FILE * fp, const char * format, ...) {
  va_list args;
  __builtin_va_start(args, format);
  char buf[2000];
  size_t lenbuf = (sizeof((buf)));
  char * output = ulc_vasnprintf(buf, &lenbuf, format, args);
  size_t len = lenbuf;
  __builtin_va_end(args);
  if (!output) {
    libunistring_fseterr(fp);
    return -1;
  }
  if (fwrite(output, 1, len, fp) < len) {
    if (output != buf) {
      int saved_errno = (*__errno_location());
      free(output);
      (*__errno_location()) = saved_errno;
    }
    return -1;
  }
  if (len > 2147483647) {
    (*__errno_location()) = 75;
    libunistring_fseterr(fp);
    return -1;
  }
  return len;
}

c_tu_end sourceTU

end Libunistring.LibUnistdio.UlcFprintf
