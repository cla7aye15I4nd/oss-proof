import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Liblber.Bprint

open C99

c_tu_begin sourceTU "libraries/liblber/bprint.c"

c_include "stdarg.h"


c_typedef unsigned long size_t;

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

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

c_global extern FILE * stderr;

c_proto extern int fflush(FILE * __stream);

c_pp "extern int sprintf(char *restrict, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int sprintf(char * __s, const char * __format, ...);

c_pp "extern int vsnprintf(char *restrict, size_t, const char *restrict, __builtin_va_list ) __attribute__((nothrow));"
c_proto extern int vsnprintf(char * __s, size_t __maxlen, const char * __format, va_list __arg);

c_pp "extern int fputs(const char *restrict, FILE *restrict) __attribute__((nonnull(2)));"
c_proto extern int fputs(const char * __s, FILE * __stream);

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

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_typedef unsigned long ber_tag_t;

c_typedef unsigned long ber_len_t;

c_typedef int * (*BER_ERRNO_FN)(void);

c_typedef void (*BER_LOG_PRINT_FN)(const char *);

c_fwd struct berelement;

c_typedef struct berelement BerElement;

c_proto extern void ber_error_print(const char * data);

c_proto extern void ber_bprint(const char * data, ber_len_t len);

c_proto extern void ber_dump(BerElement * ber, int inout);

c_proto extern int ber_get_option(void * item, int option, void * outvalue);

c_proto extern int * ber_errno_addr(void);

c_global extern BER_LOG_PRINT_FN ber_pvt_log_print;

c_proto extern int ber_pvt_log_printf(int errlvl, int loglvl, const char * fmt, ...);

c_typedef void (*BER_LOG_FN)(FILE *, const char *, int, const char *, ...);

c_global extern BER_ERRNO_FN ber_int_errno_fn;

c_struct lber_options {
  short lbo_valid;
  unsigned short lbo_options;
  int lbo_debug;
};

c_proto extern int ber_pvt_log_output(const char * subsystem, int level, const char * fmt, ...);

c_struct berelement {
  struct lber_options ber_opts;
  ber_tag_t ber_tag;
  ber_len_t ber_len;
  ber_tag_t ber_usertag;
  char * ber_buf;
  char * ber_ptr;
  char * ber_end;
  char * ber_sos_ptr;
  char * ber_rwptr;
  void * ber_memctx;
};

c_proto extern int ber_log_bprint(int errlvl, int loglvl, const char * data, ber_len_t len);

c_proto extern int ber_log_dump(int errlvl, int loglvl, BerElement * ber, int inout);

c_global extern BER_LOG_FN ber_int_log_proc;

c_global extern FILE * ber_pvt_err_file;

c_global BER_LOG_FN ber_int_log_proc = ((void *)0);

c_global FILE * ber_pvt_err_file = ((void *)0);

c_global BER_ERRNO_FN ber_int_errno_fn = ((void *)0);

c_fn int * ber_errno_addr(void) {
  static int ber_int_errno = 0;
  if (ber_int_errno_fn) {
    return (*ber_int_errno_fn)();
  }
  return &ber_int_errno;
}

c_fn void ber_error_print(const char * data) {
  ((void)(sizeof(((data != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (data != ((void *)0)) { } else __assert_fail("data != NULL", "bprint.c", 75, __PRETTY_FUNCTION__); }));
  if (!ber_pvt_err_file)
    ber_pvt_err_file = stderr;
  fputs(data, ber_pvt_err_file);
  if (ber_pvt_err_file != stderr) {
    fputs(data, stderr);
    fflush(stderr);
  }
  fflush(ber_pvt_err_file);
}

c_global BER_LOG_PRINT_FN ber_pvt_log_print = ber_error_print;

c_fn int ber_pvt_log_output(const char * subsystem, int level, const char * fmt, ...) {
  char buf[1024];
  va_list vl;
  __builtin_va_start(vl, fmt);
  if (ber_int_log_proc != ((void *)0)) {
    ber_int_log_proc(ber_pvt_err_file, subsystem, level, fmt, vl);
  } else {
    int level;
    ber_get_option(((void *)0), 2, &level);
    buf[(sizeof((buf))) - 1] = '\x00';
    vsnprintf(buf, (sizeof((buf))) - 1, fmt, vl);
    if (((16) & (level))) {
      (*ber_pvt_log_print)(buf);
    }
  }
  __builtin_va_end(vl);
  return 1;
}

c_fn int ber_pvt_log_printf(int errlvl, int loglvl, const char * fmt, ...) {
  char buf[1024];
  va_list ap;
  ((void)(sizeof(((fmt != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (fmt != ((void *)0)) { } else __assert_fail("fmt != NULL", "bprint.c", 128, __PRETTY_FUNCTION__); }));
  if (!((errlvl) & (loglvl))) {
    return 0;
  }
  __builtin_va_start(ap, fmt);
  buf[(sizeof((buf))) - 1] = '\x00';
  vsnprintf(buf, (sizeof((buf))) - 1, fmt, ap);
  __builtin_va_end(ap);
  (*ber_pvt_log_print)(buf);
  return 1;
}

c_fn int ber_log_bprint(int errlvl, int loglvl, const char * data, ber_len_t len) {
  ((void)(sizeof(((data != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (data != ((void *)0)) { } else __assert_fail("data != NULL", "bprint.c", 169, __PRETTY_FUNCTION__); }));
  if (!((errlvl) & (loglvl))) {
    return 0;
  }
  ber_bprint(data, len);
  return 1;
}

c_fn void ber_bprint(const char * data, ber_len_t len) {
  static const char hexdig[17] = "0123456789abcdef";
  char line[80];
  ber_len_t i;
  ((void)(sizeof(((data != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (data != ((void *)0)) { } else __assert_fail("data != NULL", "bprint.c", 191, __PRETTY_FUNCTION__); }));
  line[0] = '\x0a';
  line[1] = '\x00';
  for (i = 0; i < len; i++) {
    int n = i % 16;
    unsigned int off;
    if (!n) {
      if (i)
        (*ber_pvt_log_print)(line);
      memset(line, ' ', (sizeof((line))) - 2);
      line[(sizeof((line))) - 2] = '\x0a';
      line[(sizeof((line))) - 1] = '\x00';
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
    if (((*__ctype_b_loc())[(int)(((unsigned char)data[i]))] & (unsigned short)_ISprint)) {
      line[60 + n] = data[i];
    } else {
      line[60 + n] = '.';
    }
  }
  (*ber_pvt_log_print)(line);
}

c_fn int ber_log_dump(int errlvl, int loglvl, BerElement * ber, int inout) {
  ((void)(sizeof(((ber != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (ber != ((void *)0)) { } else __assert_fail("ber != NULL", "bprint.c", 240, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((((ber)->ber_opts.lbo_valid == 2)) ? 1 : 0))), __c_stmt_expr({ if ((ber)->ber_opts.lbo_valid == 2) { } else __assert_fail("LBER_VALID( ber )", "bprint.c", 241, __PRETTY_FUNCTION__); }));
  if (!((errlvl) & (loglvl))) {
    return 0;
  }
  ber_dump(ber, inout);
  return 1;
}

c_fn void ber_dump(BerElement * ber, int inout) {
  char buf[132];
  ber_len_t len;
  const char * ptr;
  ((void)(sizeof(((ber != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (ber != ((void *)0)) { } else __assert_fail("ber != NULL", "bprint.c", 260, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((((ber)->ber_opts.lbo_valid == 2)) ? 1 : 0))), __c_stmt_expr({ if ((ber)->ber_opts.lbo_valid == 2) { } else __assert_fail("LBER_VALID( ber )", "bprint.c", 261, __PRETTY_FUNCTION__); }));
  if (inout == 1) {
    len = ((ber)->ber_end - (ber)->ber_ptr);
    ptr = ber->ber_ptr;
  } else {
    len = ((ber)->ber_ptr - (ber)->ber_buf);
    ptr = ber->ber_buf;
  }
  sprintf(buf, "ber_dump: buf=%p ptr=%p end=%p len=%ld\x0a", (void *)ber->ber_buf, (void *)ber->ber_ptr, (void *)ber->ber_end, (long)len);
  (void)(*ber_pvt_log_print)(buf);
  if (ptr != ((void *)0)) {
    ber_bprint(ptr, len);
  }
}

c_fwd struct seqorset;

c_typedef struct seqorset Seqorset;

c_fn int ber_log_sos_dump(int errlvl, int loglvl, Seqorset * sos) {
  return 0;
}

c_fn void ber_sos_dump(Seqorset * sos) {
}

c_tu_end sourceTU

end OpenLDAP.Liblber.Bprint
