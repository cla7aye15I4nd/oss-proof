import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Crypto.Cryptlib

open C99

c_tu_begin sourceTU "crypto/cryptlib.c"

c_include "stdarg.h"

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_pp "extern void abort(void) __attribute__((nothrow, cold, noreturn));"
c_proto extern void abort(void);

c_fwd struct __va_list_tag;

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

c_pp "extern int vfprintf(FILE *restrict, const char *restrict, __builtin_va_list ) __attribute__((nonnull(1)));"
c_proto extern int vfprintf(FILE * __s, const char * __format, va_list __arg);

c_proto void OPENSSL_showfatal(const char * fmta, ...);

c_fn void OPENSSL_showfatal(const char * fmta, ...) {
  va_list ap;
  __builtin_va_start(ap, fmta);
  vfprintf(stderr, fmta, ap);
  __builtin_va_end(ap);
}

c_fn int OPENSSL_isservice(void) {
  return 0;
}

c_pp "void OPENSSL_die(const char *, const char *, int) __attribute__((noreturn));"
c_fn void OPENSSL_die(const char * message, const char * file, int line) {
  OPENSSL_showfatal("%s:%d: OpenSSL internal error: %s\x0a", file, line, message);
  abort();
}

c_tu_end sourceTU

end OpenSSL.Crypto.Cryptlib
