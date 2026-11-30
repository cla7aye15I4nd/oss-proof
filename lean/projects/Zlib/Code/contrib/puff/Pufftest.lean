-- upstream-unit: zlib-tools contrib/puff/pufftest.c
import C99.DSL.Code
import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Zlib.Code.contrib.puff.Pufftest

open C99

c_tu_begin sourceTU "pufftest.c"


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

c_pp "extern int fclose(FILE *) __attribute__((nonnull(1)));"
c_proto extern int fclose(FILE * __stream);

c_pp "extern FILE * fopen(const char *restrict, const char *restrict) __attribute__((malloc));"
c_proto extern FILE * fopen(const char * __filename, const char * __modes);

c_pp "extern int fprintf(FILE *restrict, const char *restrict, ...) __attribute__((nonnull(1)));"
c_proto extern int fprintf(FILE * __stream, const char * __format, ...);

c_pp "extern unsigned long fread(void *restrict, size_t, size_t, FILE *restrict) __attribute__((nonnull(4)));"
c_proto extern unsigned long fread(void * __ptr, size_t __size, size_t __n, FILE * __stream);

c_pp "extern unsigned long fwrite(const void *restrict, size_t, size_t, FILE *restrict) __attribute__((nonnull(4)));"
c_proto extern unsigned long fwrite(const void * __ptr, size_t __size, size_t __n, FILE * __s);

c_pp "extern int atoi(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern int atoi(const char * __nptr);

c_pp "extern long strtol(const char *restrict, char **restrict, int) __attribute__((nothrow, nonnull(1)));"
c_proto extern long strtol(const char * __nptr, char * * __endptr, int __base);

c_pp "extern inline int atoi(const char *) __attribute__((pure, nonnull(1), gnu_inline, nothrow));"
c_pp "extern inline __attribute__((gnu_inline)) int atoi(const char * __nptr) {"
c_pp "  return (int)strtol(__nptr, (char * *)((void *)0), 10);"
c_pp "}"

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void * realloc(void *, size_t) __attribute__((nothrow));"
c_proto extern void * realloc(void * __ptr, size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_proto int puff(unsigned char * dest, unsigned long * destlen, const unsigned char * source, unsigned long * sourcelen);

#[unproved]
c_fn static size_t bythirds(size_t size) {
  int n;
  size_t m;
  m = size;
  for (n = 0; m; n++)
    m >>= 1;
  if (n < 3)
    return size + 1;
  n -= 3;
  m = size >> n;
  m += m == 6 ? 2 : 1;
  m <<= n;
  return m > size ? m : (size_t)(-1);
}

abbrev «bythirds» := sourceTU_fn_bythirds

#[unproved]
c_fn static void * load(const char * name, size_t * len) {
  size_t size;
  void * buf;
  void * swap;
  FILE * in;
  *len = 0;
  buf = malloc(size = 4096);
  if (buf == ((void *)0))
    return ((void *)0);
  in = name == ((void *)0) ? stdin : fopen(name, "rb");
  if (in != ((void *)0)) {
    for (; ; ) {
      *len += fread((char *)buf + *len, 1, size - *len, in);
      if (*len < size)
        break;
      size = bythirds(size);
      if (size == *len || (swap = realloc(buf, size)) == ((void *)0)) {
        free(buf);
        buf = ((void *)0);
        break;
      }
      buf = swap;
    }
    fclose(in);
  }
  return buf;
}

abbrev «load» := sourceTU_fn_load

#[unproved]
c_fn int main(int argc, char * * argv) {
  int ret;
  int put = 0;
  int fail = 0;
  unsigned int skip = 0;
  char * arg;
  char * name = ((void *)0);
  unsigned char * source = ((void *)0);
  unsigned char * dest;
  size_t len = 0;
  unsigned long sourcelen;
  unsigned long destlen;
  while (arg = *++argv, .-argc)
    if (arg[0] == '-') {
      if (arg[1] == 'w' && arg[2] == 0)
        put = 1;
      else
        if (arg[1] == 'f' && arg[2] == 0)
          fail = 1, put = 1;
        else
          if (arg[1] >= '0' && arg[1] <= '9')
            skip = (unsigned int)atoi(arg + 1);
          else {
            fprintf(stderr, "invalid option %s\x0a", arg);
            return 3;
          }
    } else
      if (name != ((void *)0)) {
        fprintf(stderr, "only one file name allowed\x0a");
        return 3;
      } else
        name = arg;
  source = load(name, &len);
  if (source == ((void *)0)) {
    fprintf(stderr, "memory allocation failure\x0a");
    return 4;
  }
  if (len == 0) {
    fprintf(stderr, "could not read %s, or it was empty\x0a", name == ((void *)0) ? "<stdin>" : name);
    free(source);
    return 3;
  }
  if (skip >= len) {
    fprintf(stderr, "skip request of %d leaves no input\x0a", skip);
    free(source);
    return 3;
  }
  len -= skip;
  sourcelen = (unsigned long)len;
  ret = puff(((unsigned char *)0), &destlen, source + skip, &sourcelen);
  if (ret)
    fprintf(stderr, "puff() failed with return code %d\x0a", ret);
  else {
    fprintf(stderr, "puff() succeeded uncompressing %lu bytes\x0a", destlen);
    if (sourcelen < len)
      fprintf(stderr, "%lu compressed bytes unused\x0a", len - sourcelen);
  }
  if (put && ret == 0) {
    if (fail)
      destlen >>= 1;
    dest = malloc(destlen);
    if (dest == ((void *)0)) {
      fprintf(stderr, "memory allocation failure\x0a");
      free(source);
      return 4;
    }
    puff(dest, &destlen, source + skip, &sourcelen);
    ;
    fwrite(dest, 1, destlen, stdout);
    free(dest);
  }
  free(source);
  return ret;
}

abbrev «main» := sourceTU_fn_main

c_tu_end sourceTU

end Zlib.Code.contrib.puff.Pufftest
