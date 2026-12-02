import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libidn2.Gl.Getline

open C99

c_tu_begin sourceTU "gl/getline.c"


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

c_pp "extern __ssize_t __getdelim(char **restrict, size_t *restrict, int, FILE *restrict) __attribute__((nonnull(4)));"
c_proto extern __ssize_t __getdelim(char * * __lineptr, size_t * __n, int __delimiter, FILE * __stream);

c_pp "__ssize_t __getdelim(char **restrict, size_t *restrict, int, FILE *restrict) __attribute__((nonnull(4), nonnull(1, 2, 4)));"

c_pp "ssize_t rpl_getline(char **restrict, size_t *restrict, FILE *restrict) __attribute__((nonnull(1, 2, 3)));"
c_proto ssize_t rpl_getline(char * * lineptr, size_t * linesize, FILE * stream);

c_fn ssize_t rpl_getline(char * * lineptr, size_t * n, FILE * stream) {
  return __getdelim(lineptr, n, '\x0a', stream);
}

c_tu_end sourceTU

end Libidn2.Gl.Getline
