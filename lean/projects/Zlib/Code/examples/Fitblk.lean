-- upstream-unit: zlib-tools examples/fitblk.c
import C99.DSL.Code
import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Zlib.Code.examples.Fitblk

open C99

c_tu_begin sourceTU "fitblk.c"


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

c_global extern FILE * stderr;

c_pp "extern int fprintf(FILE *restrict, const char *restrict, ...) __attribute__((nonnull(1)));"
c_proto extern int fprintf(FILE * __stream, const char * __format, ...);

c_pp "extern unsigned long fread(void *restrict, size_t, size_t, FILE *restrict) __attribute__((nonnull(4)));"
c_proto extern unsigned long fread(void * __ptr, size_t __size, size_t __n, FILE * __stream);

c_pp "extern unsigned long fwrite(const void *restrict, size_t, size_t, FILE *restrict) __attribute__((nonnull(4)));"
c_proto extern unsigned long fwrite(const void * __ptr, size_t __size, size_t __n, FILE * __s);

c_pp "extern int feof(FILE *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int feof(FILE * __stream);

c_pp "extern int ferror(FILE *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int ferror(FILE * __stream);

c_pp "extern long strtol(const char *restrict, char **restrict, int) __attribute__((nothrow, nonnull(1)));"
c_proto extern long strtol(const char * __nptr, char * * __endptr, int __base);

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_pp "extern void exit(int) __attribute__((nothrow, noreturn));"
c_proto extern void exit(int __status);

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_typedef unsigned char Byte;

c_typedef unsigned int uInt;

c_typedef unsigned long uLong;

c_typedef Byte Bytef;

c_typedef void * voidpf;

c_typedef voidpf (*alloc_func)(voidpf, uInt, uInt);

c_typedef void (*free_func)(voidpf, voidpf);

c_fwd struct internal_state;

c_struct z_stream_s {
  Bytef * next_in;
  uInt avail_in;
  uLong total_in;
  Bytef * next_out;
  uInt avail_out;
  uLong total_out;
  char * msg;
  struct internal_state * state;
  alloc_func zalloc;
  free_func zfree;
  voidpf opaque;
  int data_type;
  uLong adler;
  uLong reserved;
};

c_typedef struct z_stream_s z_stream;

c_typedef z_stream * z_streamp;

c_proto extern int deflate(z_streamp strm, int flush);

c_proto extern int deflateEnd(z_streamp strm);

c_proto extern int inflate(z_streamp strm, int flush);

c_proto extern int inflateEnd(z_streamp strm);

c_proto extern int deflateReset(z_streamp strm);

c_proto extern int inflateReset(z_streamp strm);

c_proto extern int deflateInit_(z_streamp strm, int level, const char * version, int stream_size);

c_proto extern int inflateInit_(z_streamp strm, const char * version, int stream_size);

#[unproved]
c_fn static void quit(char * why) {
  fprintf(stderr, "fitblk abort: %s\x0a", why);
  exit(1);
}

abbrev «quit» := sourceTU_fn_quit

#[unproved]
c_fn static int partcompress(FILE * in, z_streamp def) {
  int ret;
  int flush;
  unsigned char raw[4096];
  flush = 0;
  do {
    def->avail_in = fread(raw, 1, 4096, in);
    if (ferror(in))
      return (-1);
    def->next_in = raw;
    if (feof(in))
      flush = 4;
    ret = deflate(def, flush);
    ((void)(sizeof(((ret != (-2)) ? 1 : 0))), __c_stmt_expr({ if (ret != (-2)) { } else __assert_fail("ret != Z_STREAM_ERROR", "examples/fitblk.c", 87, __PRETTY_FUNCTION__); }));
  } while (def->avail_out != 0 && flush == 0);
  return ret;
}

abbrev «partcompress» := sourceTU_fn_partcompress

#[unproved]
c_fn static int recompress(z_streamp inf, z_streamp def) {
  int ret;
  int flush;
  unsigned char raw[4096];
  flush = 0;
  do {
    inf->avail_out = 4096;
    inf->next_out = raw;
    ret = inflate(inf, 0);
    ((void)(sizeof(((ret != (-2) && ret != (-3) && ret != 2) ? 1 : 0))), __c_stmt_expr({ if (ret != (-2) && ret != (-3) && ret != 2) { } else __assert_fail("ret != Z_STREAM_ERROR && ret != Z_DATA_ERROR && ret != Z_NEED_DICT", "examples/fitblk.c", 108, __PRETTY_FUNCTION__); }));
    if (ret == (-4))
      return ret;
    def->avail_in = 4096 - inf->avail_out;
    def->next_in = raw;
    if (inf->avail_out != 0)
      flush = 4;
    ret = deflate(def, flush);
    ((void)(sizeof(((ret != (-2)) ? 1 : 0))), __c_stmt_expr({ if (ret != (-2)) { } else __assert_fail("ret != Z_STREAM_ERROR", "examples/fitblk.c", 118, __PRETTY_FUNCTION__); }));
  } while (ret != 1 && def->avail_out != 0);
  return ret;
}

abbrev «recompress» := sourceTU_fn_recompress

#[unproved]
c_fn int main(int argc, char * * argv) {
  int ret;
  unsigned int size;
  unsigned int have;
  unsigned char * blk;
  unsigned char * tmp;
  z_stream def;
  z_stream inf;
  if (argc != 2)
    quit("need one argument: size of output block");
  ret = strtol(argv[1], argv + 1, 10);
  if (argv[1][0] != 0)
    quit("argument must be a number");
  if (ret < 8)
    quit("need positive size of 8 or greater");
  size = (unsigned int)ret;
  blk = malloc(size + 256);
  def.zalloc = 0;
  def.zfree = 0;
  def.opaque = 0;
  ret = deflateInit_((&def), ((-1)), "1.4.0.1-motley", (int)(sizeof(z_stream)));
  if (ret != 0 || blk == ((void *)0))
    quit("out of memory");
  def.avail_out = size + 256;
  def.next_out = blk;
  ret = partcompress(stdin, &def);
  if (ret == (-1))
    quit("error reading input");
  if (ret == 1 && def.avail_out >= 256) {
    have = size + 256 - def.avail_out;
    if (fwrite(blk, 1, have, stdout) != have || ferror(stdout))
      quit("error writing output");
    ret = deflateEnd(&def);
    ((void)(sizeof(((ret != (-2)) ? 1 : 0))), __c_stmt_expr({ if (ret != (-2)) { } else __assert_fail("ret != Z_STREAM_ERROR", "examples/fitblk.c", 171, __PRETTY_FUNCTION__); }));
    free(blk);
    fprintf(stderr, "%u bytes unused out of %u requested (all input)\x0a", size - have, size);
    return 0;
  }
  inf.zalloc = 0;
  inf.zfree = 0;
  inf.opaque = 0;
  inf.avail_in = 0;
  inf.next_in = 0;
  ret = inflateInit_((&inf), "1.4.0.1-motley", (int)(sizeof(z_stream)));
  tmp = malloc(size + 256);
  if (ret != 0 || tmp == ((void *)0))
    quit("out of memory");
  ret = deflateReset(&def);
  ((void)(sizeof(((ret != (-2)) ? 1 : 0))), __c_stmt_expr({ if (ret != (-2)) { } else __assert_fail("ret != Z_STREAM_ERROR", "examples/fitblk.c", 190, __PRETTY_FUNCTION__); }));
  inf.avail_in = size + 256;
  inf.next_in = blk;
  def.avail_out = size + 256;
  def.next_out = tmp;
  ret = recompress(&inf, &def);
  if (ret == (-4))
    quit("out of memory");
  ret = inflateReset(&inf);
  ((void)(sizeof(((ret != (-2)) ? 1 : 0))), __c_stmt_expr({ if (ret != (-2)) { } else __assert_fail("ret != Z_STREAM_ERROR", "examples/fitblk.c", 203, __PRETTY_FUNCTION__); }));
  ret = deflateReset(&def);
  ((void)(sizeof(((ret != (-2)) ? 1 : 0))), __c_stmt_expr({ if (ret != (-2)) { } else __assert_fail("ret != Z_STREAM_ERROR", "examples/fitblk.c", 205, __PRETTY_FUNCTION__); }));
  inf.avail_in = size - 8;
  inf.next_in = tmp;
  def.avail_out = size;
  def.next_out = blk;
  ret = recompress(&inf, &def);
  if (ret == (-4))
    quit("out of memory");
  ((void)(sizeof(((ret == 1) ? 1 : 0))), __c_stmt_expr({ if (ret == 1) { } else __assert_fail("ret == Z_STREAM_END", "examples/fitblk.c", 215, __PRETTY_FUNCTION__); }));
  have = size - def.avail_out;
  if (fwrite(blk, 1, have, stdout) != have || ferror(stdout))
    quit("error writing output");
  free(tmp);
  ret = inflateEnd(&inf);
  ((void)(sizeof(((ret != (-2)) ? 1 : 0))), __c_stmt_expr({ if (ret != (-2)) { } else __assert_fail("ret != Z_STREAM_ERROR", "examples/fitblk.c", 225, __PRETTY_FUNCTION__); }));
  ret = deflateEnd(&def);
  ((void)(sizeof(((ret != (-2)) ? 1 : 0))), __c_stmt_expr({ if (ret != (-2)) { } else __assert_fail("ret != Z_STREAM_ERROR", "examples/fitblk.c", 227, __PRETTY_FUNCTION__); }));
  free(blk);
  fprintf(stderr, "%u bytes unused out of %u requested (%lu input)\x0a", size - have, size, def.total_in);
  return 0;
}

abbrev «main» := sourceTU_fn_main

c_tu_end sourceTU

end Zlib.Code.examples.Fitblk
