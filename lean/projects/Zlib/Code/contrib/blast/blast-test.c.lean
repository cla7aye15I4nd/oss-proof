import C99.DSL

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Zlib.Clients.blast_test

open C99

c_tu_begin sourceTU "contrib/blast/blast-test.c"


c_typedef unsigned int (*blast_in)(void *, unsigned char * *);

c_typedef int (*blast_out)(void *, unsigned char *, unsigned int);

c_proto int blast(blast_in infun, void * inhow, blast_out outfun, void * outhow, unsigned int * left, unsigned char * * in);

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

c_global extern FILE * stderr;

c_pp "extern int fprintf(FILE *restrict, const char *restrict, ...) __attribute__((nonnull(1)));"
c_proto extern int fprintf(FILE * __stream, const char * __format, ...);

/- glibc's optimized stdio header inlines getchar as getc(stdin). -/
c_proto extern int getc(FILE * stream);
c_macro getchar() := getc(stdin)

c_pp "extern unsigned long fread(void *restrict, size_t, size_t, FILE *restrict) __attribute__((nonnull(4)));"
c_proto extern unsigned long fread(void * __ptr, size_t __size, size_t __n, FILE * __stream);

c_pp "extern unsigned long fwrite(const void *restrict, size_t, size_t, FILE *restrict) __attribute__((nonnull(4)));"
c_proto extern unsigned long fwrite(const void * __ptr, size_t __size, size_t __n, FILE * __s);

c_fn static unsigned int inf(void * how, unsigned char * * buf) {
  static unsigned char hold[16384];
  *buf = hold;
  return fread(hold, 1, 16384, (FILE *)how);
}

c_fn static int outf(void * how, unsigned char * buf, unsigned int len) {
  return fwrite(buf, 1, len, (FILE *)how) != len;
}

c_fn int main(void) {
  int ret;
  unsigned int left;
  left = 0;
  ret = blast(inf, stdin, outf, stdout, &left, ((void *)0));
  if (ret != 0)
    fprintf(stderr, "blast error: %d\x0a", ret);
  while (getchar() != (-1))
    left++;
  if (left)
    fprintf(stderr, "blast warning: %u unused bytes of input\x0a", left);
  return ret;
}

c_tu_end sourceTU

end Zlib.Clients.blast_test
