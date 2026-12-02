import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.UtilEt.ComErr

open C99

c_tu_begin sourceTU "src/util/et/com_err.c"

c_include "stdarg.h"

c_fwd struct __va_list_tag;

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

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

c_pp "extern int fprintf(FILE *restrict, const char *restrict, ...) __attribute__((nonnull(1)));"
c_proto extern int fprintf(FILE * __stream, const char * __format, ...);

c_pp "extern int vfprintf(FILE *restrict, const char *restrict, __builtin_va_list ) __attribute__((nonnull(1)));"
c_proto extern int vfprintf(FILE * __s, const char * __format, va_list __arg);

c_pp "extern int putc(int, FILE *) __attribute__((nonnull(2)));"
c_proto extern int putc(int __c, FILE * __stream);

c_pp "extern int fputs(const char *restrict, FILE *restrict) __attribute__((nonnull(2)));"
c_proto extern int fputs(const char * __s, FILE * __stream);

c_pp "extern char * strerror(int) __attribute__((nothrow));"
c_proto extern char * strerror(int __errnum);

c_struct __pthread_internal_list {
  struct __pthread_internal_list * __prev;
  struct __pthread_internal_list * __next;
};

c_typedef struct __pthread_internal_list __pthread_list_t;

c_struct __pthread_mutex_s {
  int __lock;
  unsigned int __count;
  int __owner;
  unsigned int __nusers;
  int __kind;
  short __spins;
  short __unused;
  __pthread_list_t __list;
};

c_typedef union {
  struct __pthread_mutex_s __data;
  char __size[40];
  long __align;
} pthread_mutex_t;

c_pp "extern void abort(void) __attribute__((nothrow, cold, noreturn));"
c_proto extern void abort(void);

c_typedef long errcode_t;

c_typedef void (*et_old_error_hook_func)(const char *, errcode_t, const char *, va_list);

c_proto extern void com_err(const char * arg0, errcode_t arg1, const char * arg2, ...);

c_proto extern void com_err_va(const char * whoami, errcode_t code, const char * fmt, va_list ap);

c_proto extern const char * error_message(errcode_t arg0);

c_proto extern et_old_error_hook_func set_com_err_hook(et_old_error_hook_func arg0);

c_proto extern et_old_error_hook_func reset_com_err_hook(void);

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_typedef char k5_os_nothread_mutex;

c_fn static inline int k5_os_nothread_mutex_finish_init(k5_os_nothread_mutex * m) {
  return 0;
}

c_fn static inline int k5_os_nothread_mutex_init(k5_os_nothread_mutex * m) {
  return 0;
}

c_fn static inline int k5_os_nothread_mutex_destroy(k5_os_nothread_mutex * m) {
  return 0;
}

c_fn static inline int k5_os_nothread_mutex_lock(k5_os_nothread_mutex * m) {
  return 0;
}

c_fn static inline int k5_os_nothread_mutex_unlock(k5_os_nothread_mutex * m) {
  return 0;
}

c_enum {
  PTHREAD_MUTEX_TIMED_NP,
  PTHREAD_MUTEX_RECURSIVE_NP,
  PTHREAD_MUTEX_ERRORCHECK_NP,
  PTHREAD_MUTEX_ADAPTIVE_NP,
  PTHREAD_MUTEX_NORMAL = 0,
  PTHREAD_MUTEX_RECURSIVE = 1,
  PTHREAD_MUTEX_ERRORCHECK = 2,
  PTHREAD_MUTEX_DEFAULT = 0
};

c_typedef pthread_mutex_t k5_os_mutex;

c_proto int k5_os_mutex_init(k5_os_mutex * m);

c_proto int k5_os_mutex_lock(k5_os_mutex * m);

c_proto int k5_os_mutex_unlock(k5_os_mutex * m);

c_typedef k5_os_mutex k5_mutex_t;

c_fn static inline int k5_mutex_init(k5_mutex_t * m) {
  return k5_os_mutex_init(m);
}

c_fn static inline int k5_mutex_finish_init(k5_mutex_t * m) {
  return (0);
}

c_fn static inline void k5_mutex_lock(k5_mutex_t * m) {
  int r = k5_os_mutex_lock(m);
  if (r != 0) {
    fprintf(stderr, "k5_mutex_lock: Received error %d (%s)\x0a", r, strerror(r));
  }
  ((void)(sizeof(((r == 0) ? 1 : 0))), __c_stmt_expr({ if (r == 0) { } else __assert_fail("r == 0", "../../include/k5-thread.h", 376, __PRETTY_FUNCTION__); }));
}

c_fn static inline void k5_mutex_unlock(k5_mutex_t * m) {
  int r = k5_os_mutex_unlock(m);
  if (r != 0) {
    fprintf(stderr, "k5_mutex_unlock: Received error %d (%s)\x0a", r, strerror(r));
  }
  ((void)(sizeof(((r == 0) ? 1 : 0))), __c_stmt_expr({ if (r == 0) { } else __assert_fail("r == 0", "../../include/k5-thread.h", 388, __PRETTY_FUNCTION__); }));
}

c_global extern k5_mutex_t com_err_hook_lock;

c_proto int com_err_finish_init(void);

c_global static et_old_error_hook_func com_err_hook = 0;

c_global k5_mutex_t com_err_hook_lock = { .__data = { 0, 0, 0, 0, PTHREAD_MUTEX_TIMED_NP, 0, 0, { ((void *)0), ((void *)0) } } };

c_fn static void default_com_err_proc(const char * whoami, errcode_t code, const char * fmt, va_list ap) {
  if (whoami) {
    fputs(whoami, stderr);
    fputs(": ", stderr);
  }
  if (code) {
    fputs(error_message(code), stderr);
    fputs(" ", stderr);
  }
  if (fmt) {
    vfprintf(stderr, fmt, ap);
  }
  putc('\x0d', stderr);
  putc('\x0a', stderr);
  fflush(stderr);
}

c_fn void com_err_va(const char * whoami, errcode_t code, const char * fmt, va_list ap) {
  int err;
  et_old_error_hook_func p;
  err = com_err_finish_init();
  if (err)
    goto best_try;
  k5_mutex_lock(&com_err_hook_lock);
  p = com_err_hook ? com_err_hook : default_com_err_proc;
  (*p)(whoami, code, fmt, ap);
  k5_mutex_unlock(&com_err_hook_lock);
  return;
  best_try:
  if (!com_err_hook)
    default_com_err_proc(whoami, code, fmt, ap);
  else
    (com_err_hook)(whoami, code, fmt, ap);
  ((void)(sizeof(((err == 0) ? 1 : 0))), __c_stmt_expr({ if (err == 0) { } else __assert_fail("err == 0", "com_err.c", 126, __PRETTY_FUNCTION__); }));
  abort();
}

c_fn void com_err(const char * whoami, errcode_t code, const char * fmt, ...) {
  va_list ap;
  __builtin_va_start(ap, fmt);
  com_err_va(whoami, code, fmt, ap);
  __builtin_va_end(ap);
}

c_fn static void com_err_lock_hook_handle(void) {
  k5_mutex_lock(&com_err_hook_lock);
}

c_fn et_old_error_hook_func set_com_err_hook(et_old_error_hook_func new_proc) {
  et_old_error_hook_func x;
  if (com_err_finish_init() != 0)
    abort();
  com_err_lock_hook_handle();
  x = com_err_hook;
  com_err_hook = new_proc;
  k5_mutex_unlock(&com_err_hook_lock);
  return x;
}

c_fn et_old_error_hook_func reset_com_err_hook(void) {
  et_old_error_hook_func x;
  if (com_err_finish_init() != 0)
    abort();
  com_err_lock_hook_handle();
  x = com_err_hook;
  com_err_hook = ((void *)0);
  k5_mutex_unlock(&com_err_hook_lock);
  return x;
}

c_tu_end sourceTU

end Krb5.UtilEt.ComErr
