-- upstream-unit: zlib-tools test/example.c
import C99.DSL.Code
import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Zlib.Code.test.Example

open C99

c_tu_begin sourceTU "example.c"


c_typedef unsigned long size_t;

c_typedef unsigned char Byte;

c_typedef unsigned int uInt;

c_typedef unsigned long uLong;

c_typedef Byte Bytef;

c_typedef uLong uLongf;

c_typedef void * voidpf;

c_typedef void * voidp;

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_typedef __off_t off_t;

c_typedef __off64_t off64_t;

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

c_proto extern const char * zlibVersion(void);

c_proto extern int deflate(z_streamp strm, int flush);

c_proto extern int deflateEnd(z_streamp strm);

c_proto extern int inflate(z_streamp strm, int flush);

c_proto extern int inflateEnd(z_streamp strm);

c_proto extern int deflateSetDictionary(z_streamp strm, const Bytef * dictionary, uInt dictLength);

c_proto extern int deflateParams(z_streamp strm, int level, int strategy);

c_proto extern int inflateSetDictionary(z_streamp strm, const Bytef * dictionary, uInt dictLength);

c_proto extern int inflateSync(z_streamp strm);

c_proto extern uLong zlibCompileFlags(void);

c_proto extern int compress(Bytef * dest, uLongf * destLen, const Bytef * source, uLong sourceLen);

c_proto extern int uncompress(Bytef * dest, uLongf * destLen, const Bytef * source, uLong sourceLen);

c_fwd struct gzFile_s;

c_typedef struct gzFile_s * gzFile;

c_proto extern int gzread(gzFile file, voidp buf, unsigned int len);

c_proto extern int gzprintf(gzFile file, const char * format, ...);

c_proto extern int gzputs(gzFile file, const char * s);

c_proto extern char * gzgets(gzFile file, char * buf, int len);

c_proto extern int gzputc(gzFile file, int c);

c_proto extern int gzgetc(gzFile file);

c_proto extern int gzungetc(int c, gzFile file);

c_proto extern int gzclose(gzFile file);

c_proto extern const char * gzerror(gzFile file, int * errnum);

c_proto extern int deflateInit_(z_streamp strm, int level, const char * version, int stream_size);

c_proto extern int inflateInit_(z_streamp strm, const char * version, int stream_size);

c_struct gzFile_s {
  unsigned int have;
  unsigned char * next;
  off64_t pos;
};

c_proto extern gzFile gzopen(const char * arg0, const char * arg1);

c_proto extern off_t gzseek(gzFile arg0, off_t arg1, int arg2);

c_proto extern off_t gztell(gzFile arg0);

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

c_pp "extern int fprintf(FILE *restrict, const char *restrict, ...) __attribute__((nonnull(1)));"
c_proto extern int fprintf(FILE * __stream, const char * __format, ...);

c_proto extern int printf(const char * __format, ...);

c_pp "extern char * strcpy(char *restrict, const char *restrict) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern char * strcpy(char * __dest, const char * __src);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_pp "extern void * calloc(size_t, size_t) __attribute__((nothrow, malloc));"
c_proto extern void * calloc(size_t __nmemb, size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_pp "extern void exit(int) __attribute__((nothrow, noreturn));"
c_proto extern void exit(int __status);

c_global static char hello[14] = "hello, hello!";

c_global static const char dictionary[6] = "hello";

c_global static uLong dictId;

c_global static alloc_func zalloc = (alloc_func)0;

c_global static free_func zfree = (free_func)0;

#[unproved]
c_fn static void test_compress(Byte * compr, uLong comprLen, Byte * uncompr, uLong uncomprLen) {
  int err;
  uLong len = (uLong)strlen(hello) + 1;
  err = compress(compr, &comprLen, (const Bytef *)hello, len);
  {
    if (err != 0) {
      fprintf(stderr, "%s error: %d\x0a", "compress", err);
      exit(1);
    }
  }
  ;
  strcpy((char *)uncompr, "garbage");
  err = uncompress(uncompr, &uncomprLen, compr, comprLen);
  {
    if (err != 0) {
      fprintf(stderr, "%s error: %d\x0a", "uncompress", err);
      exit(1);
    }
  }
  ;
  if (strcmp((char *)uncompr, hello)) {
    fprintf(stderr, "bad uncompress\x0a");
    exit(1);
  } else {
    printf("uncompress(): %s\x0a", (char *)uncompr);
  }
}

abbrev «test_compress» := sourceTU_fn_test_compress

#[unproved]
c_fn static void test_gzio(const char * fname, Byte * uncompr, uLong uncomprLen) {
  int err;
  int len = (int)strlen(hello) + 1;
  gzFile file;
  off_t pos;
  file = gzopen(fname, "wb");
  if (file == ((void *)0)) {
    fprintf(stderr, "gzopen error\x0a");
    exit(1);
  }
  gzputc(file, 'h');
  if (gzputs(file, "ello") != 4) {
    fprintf(stderr, "gzputs err: %s\x0a", gzerror(file, &err));
    exit(1);
  }
  if (gzprintf(file, ", %s!", "hello") != 8) {
    fprintf(stderr, "gzprintf err: %s\x0a", gzerror(file, &err));
    exit(1);
  }
  gzseek(file, 1L, 1);
  gzclose(file);
  file = gzopen(fname, "rb");
  if (file == ((void *)0)) {
    fprintf(stderr, "gzopen error\x0a");
    exit(1);
  }
  strcpy((char *)uncompr, "garbage");
  if (gzread(file, uncompr, (unsigned int)uncomprLen) != len) {
    fprintf(stderr, "gzread err: %s\x0a", gzerror(file, &err));
    exit(1);
  }
  if (strcmp((char *)uncompr, hello)) {
    fprintf(stderr, "bad gzread: %s\x0a", (char *)uncompr);
    exit(1);
  } else {
    printf("gzread(): %s\x0a", (char *)uncompr);
  }
  pos = gzseek(file, -8L, 1);
  if (pos != 6 || gztell(file) != pos) {
    fprintf(stderr, "gzseek error, pos=%ld, gztell=%ld\x0a", (long)pos, (long)gztell(file));
    exit(1);
  }
  if (((file)->have ? ((file)->have.-, (file)->pos++, *((file)->next)++) : (gzgetc)(file)) != ' ') {
    fprintf(stderr, "gzgetc error\x0a");
    exit(1);
  }
  if (gzungetc(' ', file) != ' ') {
    fprintf(stderr, "gzungetc error\x0a");
    exit(1);
  }
  gzgets(file, (char *)uncompr, (int)uncomprLen);
  if (strlen((char *)uncompr) != 7) {
    fprintf(stderr, "gzgets err after gzseek: %s\x0a", gzerror(file, &err));
    exit(1);
  }
  if (strcmp((char *)uncompr, hello + 6)) {
    fprintf(stderr, "bad gzgets after gzseek\x0a");
    exit(1);
  } else {
    printf("gzgets() after gzseek: %s\x0a", (char *)uncompr);
  }
  gzclose(file);
}

abbrev «test_gzio» := sourceTU_fn_test_gzio

#[unproved]
c_fn static void test_deflate(Byte * compr, uLong comprLen) {
  z_stream c_stream;
  int err;
  uLong len = (uLong)strlen(hello) + 1;
  c_stream.zalloc = zalloc;
  c_stream.zfree = zfree;
  c_stream.opaque = (voidpf)0;
  err = deflateInit_((&c_stream), ((-1)), "1.4.0.1-motley", (int)(sizeof(z_stream)));
  {
    if (err != 0) {
      fprintf(stderr, "%s error: %d\x0a", "deflateInit", err);
      exit(1);
    }
  }
  ;
  c_stream.next_in = (unsigned char *)hello;
  c_stream.next_out = compr;
  while (c_stream.total_in != len && c_stream.total_out < comprLen) {
    c_stream.avail_in = c_stream.avail_out = 1;
    err = deflate(&c_stream, 0);
    {
      if (err != 0) {
        fprintf(stderr, "%s error: %d\x0a", "deflate", err);
        exit(1);
      }
    }
    ;
  }
  for (; ; ) {
    c_stream.avail_out = 1;
    err = deflate(&c_stream, 4);
    if (err == 1)
      break;
    {
      if (err != 0) {
        fprintf(stderr, "%s error: %d\x0a", "deflate", err);
        exit(1);
      }
    }
    ;
  }
  err = deflateEnd(&c_stream);
  {
    if (err != 0) {
      fprintf(stderr, "%s error: %d\x0a", "deflateEnd", err);
      exit(1);
    }
  }
  ;
}

abbrev «test_deflate» := sourceTU_fn_test_deflate

#[unproved]
c_fn static void test_inflate(Byte * compr, uLong comprLen, Byte * uncompr, uLong uncomprLen) {
  int err;
  z_stream d_stream;
  strcpy((char *)uncompr, "garbage");
  d_stream.zalloc = zalloc;
  d_stream.zfree = zfree;
  d_stream.opaque = (voidpf)0;
  d_stream.next_in = compr;
  d_stream.avail_in = 0;
  d_stream.next_out = uncompr;
  err = inflateInit_((&d_stream), "1.4.0.1-motley", (int)(sizeof(z_stream)));
  {
    if (err != 0) {
      fprintf(stderr, "%s error: %d\x0a", "inflateInit", err);
      exit(1);
    }
  }
  ;
  while (d_stream.total_out < uncomprLen && d_stream.total_in < comprLen) {
    d_stream.avail_in = d_stream.avail_out = 1;
    err = inflate(&d_stream, 0);
    if (err == 1)
      break;
    {
      if (err != 0) {
        fprintf(stderr, "%s error: %d\x0a", "inflate", err);
        exit(1);
      }
    }
    ;
  }
  err = inflateEnd(&d_stream);
  {
    if (err != 0) {
      fprintf(stderr, "%s error: %d\x0a", "inflateEnd", err);
      exit(1);
    }
  }
  ;
  if (strcmp((char *)uncompr, hello)) {
    fprintf(stderr, "bad inflate\x0a");
    exit(1);
  } else {
    printf("inflate(): %s\x0a", (char *)uncompr);
  }
}

abbrev «test_inflate» := sourceTU_fn_test_inflate

#[unproved]
c_fn static void test_large_deflate(Byte * compr, uLong comprLen, Byte * uncompr, uLong uncomprLen) {
  z_stream c_stream;
  int err;
  c_stream.zalloc = zalloc;
  c_stream.zfree = zfree;
  c_stream.opaque = (voidpf)0;
  err = deflateInit_((&c_stream), (1), "1.4.0.1-motley", (int)(sizeof(z_stream)));
  {
    if (err != 0) {
      fprintf(stderr, "%s error: %d\x0a", "deflateInit", err);
      exit(1);
    }
  }
  ;
  c_stream.next_out = compr;
  c_stream.avail_out = (uInt)comprLen;
  c_stream.next_in = uncompr;
  c_stream.avail_in = (uInt)uncomprLen;
  err = deflate(&c_stream, 0);
  {
    if (err != 0) {
      fprintf(stderr, "%s error: %d\x0a", "deflate", err);
      exit(1);
    }
  }
  ;
  if (c_stream.avail_in != 0) {
    fprintf(stderr, "deflate not greedy\x0a");
    exit(1);
  }
  deflateParams(&c_stream, 0, 0);
  c_stream.next_in = compr;
  c_stream.avail_in = (uInt)uncomprLen / 2;
  err = deflate(&c_stream, 0);
  {
    if (err != 0) {
      fprintf(stderr, "%s error: %d\x0a", "deflate", err);
      exit(1);
    }
  }
  ;
  deflateParams(&c_stream, 9, 1);
  c_stream.next_in = uncompr;
  c_stream.avail_in = (uInt)uncomprLen;
  err = deflate(&c_stream, 0);
  {
    if (err != 0) {
      fprintf(stderr, "%s error: %d\x0a", "deflate", err);
      exit(1);
    }
  }
  ;
  err = deflate(&c_stream, 4);
  if (err != 1) {
    fprintf(stderr, "deflate should report Z_STREAM_END\x0a");
    exit(1);
  }
  err = deflateEnd(&c_stream);
  {
    if (err != 0) {
      fprintf(stderr, "%s error: %d\x0a", "deflateEnd", err);
      exit(1);
    }
  }
  ;
}

abbrev «test_large_deflate» := sourceTU_fn_test_large_deflate

#[unproved]
c_fn static void test_large_inflate(Byte * compr, uLong comprLen, Byte * uncompr, uLong uncomprLen) {
  int err;
  z_stream d_stream;
  strcpy((char *)uncompr, "garbage");
  d_stream.zalloc = zalloc;
  d_stream.zfree = zfree;
  d_stream.opaque = (voidpf)0;
  d_stream.next_in = compr;
  d_stream.avail_in = (uInt)comprLen;
  err = inflateInit_((&d_stream), "1.4.0.1-motley", (int)(sizeof(z_stream)));
  {
    if (err != 0) {
      fprintf(stderr, "%s error: %d\x0a", "inflateInit", err);
      exit(1);
    }
  }
  ;
  for (; ; ) {
    d_stream.next_out = uncompr;
    d_stream.avail_out = (uInt)uncomprLen;
    err = inflate(&d_stream, 0);
    if (err == 1)
      break;
    {
      if (err != 0) {
        fprintf(stderr, "%s error: %d\x0a", "large inflate", err);
        exit(1);
      }
    }
    ;
  }
  err = inflateEnd(&d_stream);
  {
    if (err != 0) {
      fprintf(stderr, "%s error: %d\x0a", "inflateEnd", err);
      exit(1);
    }
  }
  ;
  if (d_stream.total_out != 2 * uncomprLen + uncomprLen / 2) {
    fprintf(stderr, "bad large inflate: %lu\x0a", d_stream.total_out);
    exit(1);
  } else {
    printf("large_inflate(): OK\x0a");
  }
}

abbrev «test_large_inflate» := sourceTU_fn_test_large_inflate

#[unproved]
c_fn static void test_flush(Byte * compr, uLong * comprLen) {
  z_stream c_stream;
  int err;
  uInt len = (uInt)strlen(hello) + 1;
  c_stream.zalloc = zalloc;
  c_stream.zfree = zfree;
  c_stream.opaque = (voidpf)0;
  err = deflateInit_((&c_stream), ((-1)), "1.4.0.1-motley", (int)(sizeof(z_stream)));
  {
    if (err != 0) {
      fprintf(stderr, "%s error: %d\x0a", "deflateInit", err);
      exit(1);
    }
  }
  ;
  c_stream.next_in = (unsigned char *)hello;
  c_stream.next_out = compr;
  c_stream.avail_in = 3;
  c_stream.avail_out = (uInt)*comprLen;
  err = deflate(&c_stream, 3);
  {
    if (err != 0) {
      fprintf(stderr, "%s error: %d\x0a", "deflate", err);
      exit(1);
    }
  }
  ;
  compr[3]++;
  c_stream.avail_in = len - 3;
  err = deflate(&c_stream, 4);
  if (err != 1) {
    {
      if (err != 0) {
        fprintf(stderr, "%s error: %d\x0a", "deflate", err);
        exit(1);
      }
    }
    ;
  }
  err = deflateEnd(&c_stream);
  {
    if (err != 0) {
      fprintf(stderr, "%s error: %d\x0a", "deflateEnd", err);
      exit(1);
    }
  }
  ;
  *comprLen = c_stream.total_out;
}

abbrev «test_flush» := sourceTU_fn_test_flush

#[unproved]
c_fn static void test_sync(Byte * compr, uLong comprLen, Byte * uncompr, uLong uncomprLen) {
  int err;
  z_stream d_stream;
  strcpy((char *)uncompr, "garbage");
  d_stream.zalloc = zalloc;
  d_stream.zfree = zfree;
  d_stream.opaque = (voidpf)0;
  d_stream.next_in = compr;
  d_stream.avail_in = 2;
  err = inflateInit_((&d_stream), "1.4.0.1-motley", (int)(sizeof(z_stream)));
  {
    if (err != 0) {
      fprintf(stderr, "%s error: %d\x0a", "inflateInit", err);
      exit(1);
    }
  }
  ;
  d_stream.next_out = uncompr;
  d_stream.avail_out = (uInt)uncomprLen;
  err = inflate(&d_stream, 0);
  {
    if (err != 0) {
      fprintf(stderr, "%s error: %d\x0a", "inflate", err);
      exit(1);
    }
  }
  ;
  d_stream.avail_in = (uInt)comprLen - 2;
  err = inflateSync(&d_stream);
  {
    if (err != 0) {
      fprintf(stderr, "%s error: %d\x0a", "inflateSync", err);
      exit(1);
    }
  }
  ;
  err = inflate(&d_stream, 4);
  if (err != 1) {
    fprintf(stderr, "inflate should report Z_STREAM_END\x0a");
    exit(1);
  }
  err = inflateEnd(&d_stream);
  {
    if (err != 0) {
      fprintf(stderr, "%s error: %d\x0a", "inflateEnd", err);
      exit(1);
    }
  }
  ;
  printf("after inflateSync(): hel%s\x0a", (char *)uncompr);
}

abbrev «test_sync» := sourceTU_fn_test_sync

#[unproved]
c_fn static void test_dict_deflate(Byte * compr, uLong comprLen) {
  z_stream c_stream;
  int err;
  c_stream.zalloc = zalloc;
  c_stream.zfree = zfree;
  c_stream.opaque = (voidpf)0;
  err = deflateInit_((&c_stream), (9), "1.4.0.1-motley", (int)(sizeof(z_stream)));
  {
    if (err != 0) {
      fprintf(stderr, "%s error: %d\x0a", "deflateInit", err);
      exit(1);
    }
  }
  ;
  err = deflateSetDictionary(&c_stream, (const Bytef *)dictionary, (int)(sizeof((dictionary))));
  {
    if (err != 0) {
      fprintf(stderr, "%s error: %d\x0a", "deflateSetDictionary", err);
      exit(1);
    }
  }
  ;
  dictId = c_stream.adler;
  c_stream.next_out = compr;
  c_stream.avail_out = (uInt)comprLen;
  c_stream.next_in = (unsigned char *)hello;
  c_stream.avail_in = (uInt)strlen(hello) + 1;
  err = deflate(&c_stream, 4);
  if (err != 1) {
    fprintf(stderr, "deflate should report Z_STREAM_END\x0a");
    exit(1);
  }
  err = deflateEnd(&c_stream);
  {
    if (err != 0) {
      fprintf(stderr, "%s error: %d\x0a", "deflateEnd", err);
      exit(1);
    }
  }
  ;
}

abbrev «test_dict_deflate» := sourceTU_fn_test_dict_deflate

#[unproved]
c_fn static void test_dict_inflate(Byte * compr, uLong comprLen, Byte * uncompr, uLong uncomprLen) {
  int err;
  z_stream d_stream;
  strcpy((char *)uncompr, "garbage");
  d_stream.zalloc = zalloc;
  d_stream.zfree = zfree;
  d_stream.opaque = (voidpf)0;
  d_stream.next_in = compr;
  d_stream.avail_in = (uInt)comprLen;
  err = inflateInit_((&d_stream), "1.4.0.1-motley", (int)(sizeof(z_stream)));
  {
    if (err != 0) {
      fprintf(stderr, "%s error: %d\x0a", "inflateInit", err);
      exit(1);
    }
  }
  ;
  d_stream.next_out = uncompr;
  d_stream.avail_out = (uInt)uncomprLen;
  for (; ; ) {
    err = inflate(&d_stream, 0);
    if (err == 1)
      break;
    if (err == 2) {
      if (d_stream.adler != dictId) {
        fprintf(stderr, "unexpected dictionary");
        exit(1);
      }
      err = inflateSetDictionary(&d_stream, (const Bytef *)dictionary, (int)(sizeof((dictionary))));
    }
    {
      if (err != 0) {
        fprintf(stderr, "%s error: %d\x0a", "inflate with dict", err);
        exit(1);
      }
    }
    ;
  }
  err = inflateEnd(&d_stream);
  {
    if (err != 0) {
      fprintf(stderr, "%s error: %d\x0a", "inflateEnd", err);
      exit(1);
    }
  }
  ;
  if (strcmp((char *)uncompr, hello)) {
    fprintf(stderr, "bad inflate with dict\x0a");
    exit(1);
  } else {
    printf("inflate with dictionary: %s\x0a", (char *)uncompr);
  }
}

abbrev «test_dict_inflate» := sourceTU_fn_test_dict_inflate

#[unproved]
c_fn int main(int argc, char * * argv) {
  Byte * compr;
  Byte * uncompr;
  uLong uncomprLen = 20000;
  uLong comprLen = 3 * uncomprLen;
  static const char * myVersion = "1.4.0.1-motley";
  if (zlibVersion()[0] != myVersion[0]) {
    fprintf(stderr, "incompatible zlib version\x0a");
    exit(1);
  } else
    if (strcmp(zlibVersion(), "1.4.0.1-motley") != 0) {
      fprintf(stderr, "warning: different zlib version linked: %s\x0a", zlibVersion());
    }
  printf("zlib version %s = 0x%04x, compile flags = 0x%lx\x0a", "1.4.0.1-motley", (unsigned int)5121, zlibCompileFlags());
  compr = (Byte *)calloc((uInt)comprLen, 1);
  uncompr = (Byte *)calloc((uInt)uncomprLen, 1);
  if (compr == 0 || uncompr == 0) {
    printf("out of memory\x0a");
    exit(1);
  }
  test_compress(compr, comprLen, uncompr, uncomprLen);
  test_gzio((argc > 1 ? argv[1] : "foo.gz"), uncompr, uncomprLen);
  test_deflate(compr, comprLen);
  test_inflate(compr, comprLen, uncompr, uncomprLen);
  test_large_deflate(compr, comprLen, uncompr, uncomprLen);
  test_large_inflate(compr, comprLen, uncompr, uncomprLen);
  test_flush(compr, &comprLen);
  test_sync(compr, comprLen, uncompr, uncomprLen);
  comprLen = 3 * uncomprLen;
  test_dict_deflate(compr, comprLen);
  test_dict_inflate(compr, comprLen, uncompr, uncomprLen);
  free(compr);
  free(uncompr);
  return 0;
}

abbrev «main» := sourceTU_fn_main

c_tu_end sourceTU

end Zlib.Code.test.Example
