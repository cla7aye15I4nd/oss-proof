-- upstream-unit: zlib-tools contrib/puff/bin-writer.c
import C99.DSL.Code
import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Zlib.Code.contrib.puff.BinWriter

open C99

c_tu_begin sourceTU "bin-writer.c"


c_typedef unsigned long size_t;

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

c_global extern FILE * stdin;

c_global extern FILE * stdout;

c_pp "extern int getc(FILE *) __attribute__((nonnull(1)));"
c_proto extern int getc(FILE * __stream);

c_proto extern int getchar(void);

c_pp "extern unsigned long fwrite(const void *restrict, size_t, size_t, FILE *restrict) __attribute__((nonnull(4)));"
c_proto extern unsigned long fwrite(const void * __ptr, size_t __size, size_t __n, FILE * __s);

c_pp "extern inline int getchar(void) __attribute__((gnu_inline));"
c_pp "extern inline __attribute__((gnu_inline)) int getchar(void) {"
c_pp "  return getc(stdin);"
c_pp "}"

c_pp "extern long strtol(const char *restrict, char **restrict, int) __attribute__((nothrow, nonnull(1)));"
c_proto extern long strtol(const char * __nptr, char * * __endptr, int __base);

#[unproved]
c_fn int main(void) {
  char hexStr[3];
  int ch;
  while ((ch = getchar()) != (-1)) {
    hexStr[0] = (char)ch;
    hexStr[1] = (char)getchar();
    hexStr[2] = '\x00';
    char * endptr;
    unsigned char byte = (unsigned char)strtol(hexStr, &endptr, 16);
    fwrite(&byte, 1, 1, stdout);
    if ((ch = getchar()) == (-1))
      break;
  }
  return 0;
}

abbrev «main» := sourceTU_fn_main

c_tu_end sourceTU

end Zlib.Code.contrib.puff.BinWriter
