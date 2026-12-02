import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libidn2.Gl.Getdelim

open C99

c_tu_begin sourceTU "gl/getdelim.c"


c_typedef unsigned long size_t;

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_typedef long __ssize_t;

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

c_typedef __ssize_t ssize_t;

c_pp "extern int getc_unlocked(FILE *) __attribute__((nonnull(1)));"
c_proto extern int getc_unlocked(FILE * __stream);

c_pp "extern __ssize_t __getdelim(char **restrict, size_t *restrict, int, FILE *restrict) __attribute__((nonnull(4)));"
c_proto extern __ssize_t __getdelim(char * * __lineptr, size_t * __n, int __delimiter, FILE * __stream);

c_pp "extern void flockfile(FILE *) __attribute__((nothrow, nonnull(1)));"
c_proto extern void flockfile(FILE * __stream);

c_pp "extern void funlockfile(FILE *) __attribute__((nothrow, nonnull(1)));"
c_proto extern void funlockfile(FILE * __stream);

c_proto extern int __uflow(FILE * arg0);

c_pp "extern inline int getc_unlocked(FILE *) __attribute__((nonnull(1), gnu_inline));"
c_pp "extern inline __attribute__((gnu_inline)) int getc_unlocked(FILE * __fp) {"
c_pp "  return (__builtin_expect(((__fp)->_IO_read_ptr >= (__fp)->_IO_read_end), 0) ? __uflow(__fp) : *(unsigned char *)(__fp)->_IO_read_ptr++);"
c_pp "}"

c_pp "extern void * realloc(void *, size_t) __attribute__((nothrow));"
c_proto extern void * realloc(void * __ptr, size_t __size);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_fn static void alloc_failed(void) {
}

c_fn __ssize_t __getdelim(char * * lineptr, size_t * n, int delimiter, FILE * fp) {
  if (lineptr == ((void *)0) || n == ((void *)0)) {
    (*__errno_location()) = 22;
    return -1;
  }
  flockfile(fp);
  ssize_t result;
  if (*lineptr == ((void *)0) || *n == 0) {
    char * new_lineptr;
    *n = 120;
    new_lineptr = (char *)realloc(*lineptr, *n);
    if (new_lineptr == ((void *)0)) {
      alloc_failed();
      result = -1;
      goto unlock_return;
    }
    *lineptr = new_lineptr;
  }
  {
    size_t cur_len = 0;
    for (; ; ) {
      int i;
      i = getc_unlocked(fp);
      if (i == (-1)) {
        result = -1;
        break;
      }
      if (cur_len + 1 >= *n) {
        size_t needed_max = 9223372036854775807L < (18446744073709551615UL) ? (size_t)9223372036854775807L + 1 : (18446744073709551615UL);
        size_t needed = 2 * *n + 1;
        if (needed_max < needed)
          needed = needed_max;
        if (cur_len + 1 >= needed) {
          result = -1;
          (*__errno_location()) = 75;
          goto unlock_return;
        }
        char * new_lineptr = (char *)realloc(*lineptr, needed);
        if (new_lineptr == ((void *)0)) {
          alloc_failed();
          result = -1;
          goto unlock_return;
        }
        *lineptr = new_lineptr;
        *n = needed;
      }
      (*lineptr)[cur_len] = i;
      cur_len++;
      if (i == delimiter)
        break;
    }
    (*lineptr)[cur_len] = '\x00';
    result = cur_len ? cur_len : result;
  }
  unlock_return:
  funlockfile(fp);
  return result;
}

c_tu_end sourceTU

end Libidn2.Gl.Getdelim
