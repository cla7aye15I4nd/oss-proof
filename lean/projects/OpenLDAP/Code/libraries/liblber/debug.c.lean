import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Liblber.Debug

open C99

c_tu_begin sourceTU "libraries/liblber/debug.c"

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

c_pp "extern int vsnprintf(char *restrict, size_t, const char *restrict, __builtin_va_list ) __attribute__((nothrow));"
c_proto extern int vsnprintf(char * __s, size_t __maxlen, const char * __format, va_list __arg);

c_proto extern int lutil_debug_file(FILE * file);

c_proto extern void lutil_debug(int debug, int level, const char * fmt, ...);

c_typedef void (*BER_LOG_PRINT_FN)(const char *);

c_proto extern int ber_set_option(void * item, int option, const void * invalue);

c_global extern BER_LOG_PRINT_FN ber_pvt_log_print;

c_fn int lutil_debug_file(FILE * file) {
  ber_set_option(((void *)0), 32772, file);
  return 0;
}

c_fn void lutil_debug(int debug, int level, const char * fmt, ...) {
  char buffer[4096];
  va_list vl;
  int len;
  if (!(level & debug))
    return;
  __builtin_va_start(vl, fmt);
  len = vsnprintf(buffer, (sizeof((buffer))), fmt, vl);
  __builtin_va_end(vl);
  if (len >= (sizeof((buffer))) - 2)
    buffer[(sizeof((buffer))) - 2] = '\x0a';
  ber_pvt_log_print(buffer);
}

c_tu_end sourceTU

end OpenLDAP.Liblber.Debug
