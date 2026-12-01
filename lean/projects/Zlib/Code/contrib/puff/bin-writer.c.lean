import C99.DSL

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Zlib.Clients.bin_writer

open C99

c_tu_begin sourceTU "contrib/puff/bin-writer.c"


c_typedef unsigned long size_t;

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
  int _flags2;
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
  size_t __pad5;
  int _mode;
  char _unused2[20];
};

c_global extern FILE * stdin;
c_global extern FILE * stdout;

/- glibc's optimized stdio header inlines getchar as getc(stdin). -/
c_proto extern int getc(FILE * stream);
c_macro getchar() := getc(stdin)

c_pp "extern unsigned long fwrite(const void *restrict, size_t, size_t, FILE *restrict) __attribute__((nonnull(4)));"
c_proto extern unsigned long fwrite(const void * __ptr, size_t __size, size_t __n, FILE * __s);

c_pp "extern long strtol(const char *restrict, char **restrict, int) __attribute__((nothrow, nonnull(1)));"
c_proto extern long strtol(const char * __nptr, char * * __endptr, int __base);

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

c_tu_end sourceTU

end Zlib.Clients.bin_writer
