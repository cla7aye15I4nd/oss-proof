-- upstream-unit: zlib-tools examples/zpipe.c
import C99.DSL.Code
import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Zlib.Code.examples.Zpipe

open C99

c_tu_begin sourceTU "zpipe.c"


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

c_pp "extern int fputs(const char *restrict, FILE *restrict) __attribute__((nonnull(2)));"
c_proto extern int fputs(const char * __s, FILE * __stream);

c_pp "extern unsigned long fread(void *restrict, size_t, size_t, FILE *restrict) __attribute__((nonnull(4)));"
c_proto extern unsigned long fread(void * __ptr, size_t __size, size_t __n, FILE * __stream);

c_pp "extern unsigned long fwrite(const void *restrict, size_t, size_t, FILE *restrict) __attribute__((nonnull(4)));"
c_proto extern unsigned long fwrite(const void * __ptr, size_t __size, size_t __n, FILE * __s);

c_pp "extern int feof(FILE *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int feof(FILE * __stream);

c_pp "extern int ferror(FILE *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int ferror(FILE * __stream);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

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

c_proto extern int deflateInit_(z_streamp strm, int level, const char * version, int stream_size);

c_proto extern int inflateInit_(z_streamp strm, const char * version, int stream_size);

#[unproved]
c_fn int def(FILE * source, FILE * dest, int level) {
  int ret;
  int flush;
  unsigned int have;
  z_stream strm;
  unsigned char in[16384];
  unsigned char out[16384];
  strm.zalloc = 0;
  strm.zfree = 0;
  strm.opaque = 0;
  ret = deflateInit_((&strm), (level), "1.4.0.1-motley", (int)(sizeof(z_stream)));
  if (ret != 0)
    return ret;
  do {
    strm.avail_in = fread(in, 1, 16384, source);
    if (ferror(source)) {
      (void)deflateEnd(&strm);
      return (-1);
    }
    flush = feof(source) ? 4 : 0;
    strm.next_in = in;
    do {
      strm.avail_out = 16384;
      strm.next_out = out;
      ret = deflate(&strm, flush);
      ((void)(sizeof(((ret != (-2)) ? 1 : 0))), __c_stmt_expr({ if (ret != (-2)) { } else __assert_fail("ret != Z_STREAM_ERROR", "examples/zpipe.c", 69, __PRETTY_FUNCTION__); }));
      have = 16384 - strm.avail_out;
      if (fwrite(out, 1, have, dest) != have || ferror(dest)) {
        (void)deflateEnd(&strm);
        return (-1);
      }
    } while (strm.avail_out == 0);
    ((void)(sizeof(((strm.avail_in == 0) ? 1 : 0))), __c_stmt_expr({ if (strm.avail_in == 0) { } else __assert_fail("strm.avail_in == 0", "examples/zpipe.c", 76, __PRETTY_FUNCTION__); }));
  } while (flush != 4);
  ((void)(sizeof(((ret == 1) ? 1 : 0))), __c_stmt_expr({ if (ret == 1) { } else __assert_fail("ret == Z_STREAM_END", "examples/zpipe.c", 80, __PRETTY_FUNCTION__); }));
  (void)deflateEnd(&strm);
  return 0;
}

abbrev «def» := sourceTU_fn_def

#[unproved]
c_fn int inf(FILE * source, FILE * dest) {
  int ret;
  unsigned int have;
  z_stream strm;
  unsigned char in[16384];
  unsigned char out[16384];
  strm.zalloc = 0;
  strm.zfree = 0;
  strm.opaque = 0;
  strm.avail_in = 0;
  strm.next_in = 0;
  ret = inflateInit_((&strm), "1.4.0.1-motley", (int)(sizeof(z_stream)));
  if (ret != 0)
    return ret;
  do {
    strm.avail_in = fread(in, 1, 16384, source);
    if (ferror(source)) {
      (void)inflateEnd(&strm);
      return (-1);
    }
    if (strm.avail_in == 0)
      break;
    strm.next_in = in;
    do {
      strm.avail_out = 16384;
      strm.next_out = out;
      ret = inflate(&strm, 0);
      ((void)(sizeof(((ret != (-2)) ? 1 : 0))), __c_stmt_expr({ if (ret != (-2)) { } else __assert_fail("ret != Z_STREAM_ERROR", "examples/zpipe.c", 127, __PRETTY_FUNCTION__); }));
      switch (ret) {
      case 2:
        ret = (-3);
      case (-3):
      case (-4):
        (void)inflateEnd(&strm);
      return ret;
      }
      have = 16384 - strm.avail_out;
      if (fwrite(out, 1, have, dest) != have || ferror(dest)) {
        (void)inflateEnd(&strm);
        return (-1);
      }
    } while (strm.avail_out == 0);
  } while (ret != 1);
  (void)inflateEnd(&strm);
  return ret == 1 ? 0 : (-3);
}

abbrev «inf» := sourceTU_fn_inf

#[unproved]
c_fn void zerr(int ret) {
  fputs("zpipe: ", stderr);
  switch (ret) {
  case (-1):
    if (ferror(stdin))
      fputs("error reading stdin\x0a", stderr);
  if (ferror(stdout))
    fputs("error writing stdout\x0a", stderr);
  break;
  case (-2):
    fputs("invalid compression level\x0a", stderr);
  break;
  case (-3):
    fputs("invalid or incomplete deflate data\x0a", stderr);
  break;
  case (-4):
    fputs("out of memory\x0a", stderr);
  break;
  case (-6):
    fputs("zlib version mismatch!\x0a", stderr);
  }
}

abbrev «zerr» := sourceTU_fn_zerr

#[unproved]
c_fn int main(int argc, char * * argv) {
  int ret;
  ;
  ;
  if (argc == 1) {
    ret = def(stdin, stdout, (-1));
    if (ret != 0)
      zerr(ret);
    return ret;
  } else
    if (argc == 2 && strcmp(argv[1], "-d") == 0) {
      ret = inf(stdin, stdout);
      if (ret != 0)
        zerr(ret);
      return ret;
    } else {
      fputs("zpipe usage: zpipe [-d] < source > dest\x0a", stderr);
      return 1;
    }
}

abbrev «main» := sourceTU_fn_main

c_tu_end sourceTU

end Zlib.Code.examples.Zpipe
