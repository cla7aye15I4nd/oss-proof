-- upstream-unit: zlib-tools examples/gznorm.c
import C99.DSL.Code
import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Zlib.Code.examples.Gznorm

open C99

c_tu_begin sourceTU "gznorm.c"

c_include "stdarg.h"


c_typedef unsigned long size_t;

c_fwd struct __va_list_tag;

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

c_typedef __off_t off_t;

c_global extern FILE * stdin;

c_global extern FILE * stdout;

c_global extern FILE * stderr;

c_proto extern int fflush(FILE * __stream);

c_pp "extern int fprintf(FILE *restrict, const char *restrict, ...) __attribute__((nonnull(1)));"
c_proto extern int fprintf(FILE * __stream, const char * __format, ...);

c_pp "extern int vsnprintf(char *restrict, size_t, const char *restrict, __builtin_va_list ) __attribute__((nothrow));"
c_proto extern int vsnprintf(char * __s, size_t __maxlen, const char * __format, va_list __arg);

c_pp "extern int putc(int, FILE *) __attribute__((nonnull(2)));"
c_proto extern int putc(int __c, FILE * __stream);

c_pp "extern unsigned long fread(void *restrict, size_t, size_t, FILE *restrict) __attribute__((nonnull(4)));"
c_proto extern unsigned long fread(void * __ptr, size_t __size, size_t __n, FILE * __stream);

c_pp "extern unsigned long fwrite(const void *restrict, size_t, size_t, FILE *restrict) __attribute__((nonnull(4)));"
c_proto extern unsigned long fwrite(const void * __ptr, size_t __size, size_t __n, FILE * __s);

c_pp "extern int ferror(FILE *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int ferror(FILE * __stream);

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_pp "extern char * strerror(int) __attribute__((nothrow));"
c_proto extern char * strerror(int __errnum);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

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

c_proto extern int inflate(z_streamp strm, int flush);

c_proto extern int inflateEnd(z_streamp strm);

c_proto extern int inflateReset(z_streamp strm);

c_proto extern int inflateInit2_(z_streamp strm, int windowBits, const char * version, int stream_size);

c_proto extern uLong crc32_combine(uLong arg0, uLong arg1, off_t arg2);

#[unproved]
c_fn static char * aprintf(char * fmt, ...) {
  va_list args;
  __builtin_va_start(args, fmt);
  int len = vsnprintf(((void *)0), 0, fmt, args);
  __builtin_va_end(args);
  if (len < 0)
    return ((void *)0);
  char * str = malloc(len + 1);
  if (str == ((void *)0))
    return ((void *)0);
  __builtin_va_start(args, fmt);
  vsnprintf(str, len + 1, fmt, args);
  __builtin_va_end(args);
  return str;
}

abbrev «aprintf» := sourceTU_fn_aprintf

c_enum { BETWEEN, HEAD, BLOCK, TAIL };

#[unproved]
c_fn static int gzip_normalize(FILE * in, FILE * out, char * * err) {
  z_stream strm;
  strm.zalloc = 0;
  strm.zfree = 0;
  strm.opaque = 0;
  strm.avail_in = 0;
  strm.next_in = 0;
  if (inflateInit2_((&strm), (15 + 16), "1.4.0.1-motley", (int)(sizeof(z_stream))) != 0)
    do {
      inflateEnd(&strm);
      *err = aprintf("out of memory");
      return 1;
    } while (0);
  unsigned int state = BETWEEN;
  unsigned long crc = 0;
  unsigned long len = 0;
  unsigned long buf = 0;
  int num = 0;
  fwrite(__c_bytes "1f8b08000000000000ff", 1, 10, out);
  int more;
  do {
    unsigned char * put;
    int prev;
    unsigned long long memb;
    size_t tail;
    unsigned long part;
    unsigned char dat[16384];
    strm.avail_in = fread(dat, 1, 16384, in);
    if (strm.avail_in == 0)
      break;
    more = strm.avail_in == 16384;
    strm.next_in = put = dat;
    do {
      do {
        unsigned char scrap[16384];
        strm.avail_out = 16384;
        strm.next_out = scrap;
        int ret = inflate(&strm, 5);
        if (ret == (-4))
          do {
            inflateEnd(&strm);
            *err = aprintf("out of memory");
            return 1;
          } while (0);
        if (ret == (-3))
          do {
            inflateEnd(&strm);
            *err = aprintf("input invalid: %s", strm.msg);
            return 1;
          } while (0);
        if (ret != 0 && ret != (-5) && ret != 1)
          do {
            inflateEnd(&strm);
            *err = aprintf("internal error");
            return 1;
          } while (0);
        unsigned int got = 16384 - strm.avail_out;
        memb += got;
        if (memb < got)
          do {
            inflateEnd(&strm);
            *err = aprintf("overflow error");
            return 1;
          } while (0);
      } while (strm.avail_out == 0 && (strm.data_type & 128) == 0);
      switch (state) {
      case BETWEEN:
        state = HEAD;
      case HEAD:
        if (strm.data_type & 128) {
          put = strm.next_in;
          prev = num;
          memb = 0;
          state = BLOCK;
        }
      break;
      case BLOCK:
        ;
      int bits = strm.data_type & 31;
      if (prev != -1) {
        if (num - prev < 3) {
          buf += (unsigned long)*put++ << num;
          num += 8;
        }
        unsigned long last = (unsigned long)1 << prev;
        if (((buf >> prev) & 7) == 3) {
          if (num - prev < 10) {
            if (put == strm.next_in)
              break;
            buf += (unsigned long)*put++ << num;
            num += 8;
          }
          if (((buf >> prev) & 1023) == 3) {
            num = prev;
            buf &= last - 1;
          }
        } else
          if (((buf >> prev) & 6) == 0) {
            num = (prev + 10) & ~7;
            buf &= last - 1;
          }
        buf &= ~last;
        while (num >= 8) {
          putc(buf, out);
          buf >>= 8;
          num -= 8;
        }
        if (put == strm.next_in)
          bits = 0;
      }
      int mix = (strm.data_type & 128) && bits;
      unsigned char * end = strm.next_in - mix;
      if (put < end) {
        if (num)
          do {
            buf += (unsigned int)(*put++) << num;
            putc(buf, out);
            buf >>= 8;
          } while (put < end);
        else {
          fwrite(put, 1, end - put, out);
          put = end;
        }
      }
      if (mix) {
        buf += (unsigned int)(*put++) << num;
        num += 8;
        if (strm.data_type & 64) {
          num -= bits;
          if (num >= 8) {
            putc(buf, out);
            num -= 8;
            buf >>= 8;
          }
          buf &= ((unsigned long)1 << num) - 1;
        } else
          prev = num - bits;
      } else
        if (strm.data_type & 128)
          prev = num;
        else
          prev = -1;
      if ((strm.data_type & 192) == 192) {
        tail = 0;
        part = 0;
        state = TAIL;
      }
      break;
      case TAIL:
        do {
          part = (part >> 8) + ((unsigned long)(*put++) << 24);
          tail++;
          if (tail == 4) {
            off_t len2 = memb;
            if (len2 < 0 || (unsigned long long)len2 != memb)
              do {
                inflateEnd(&strm);
                *err = aprintf("overflow error");
                return 1;
              } while (0);
            crc = crc ? crc32_combine(crc, part, len2) : part;
            part = 0;
          } else
            if (tail == 8) {
              len += part;
              if (inflateReset(&strm) != 0)
                do {
                  inflateEnd(&strm);
                  *err = aprintf("internal error");
                  return 1;
                } while (0);
              state = BETWEEN;
              break;
            }
        } while (put < strm.next_in);
      break;
      }
    } while (strm.avail_in > 0);
  } while (more);
  inflateEnd(&strm);
  if (state != BETWEEN)
    do {
      inflateEnd(&strm);
      *err = aprintf("input invalid: incomplete gzip stream");
      return 1;
    } while (0);
  buf += (unsigned long)3 << num;
  putc(buf, out);
  putc(buf >> 8, out);
  if (num > 6)
    putc(0, out);
  putc(crc, out);
  putc(crc >> 8, out);
  putc(crc >> 16, out);
  putc(crc >> 24, out);
  putc(len, out);
  putc(len >> 8, out);
  putc(len >> 16, out);
  putc(len >> 24, out);
  fflush(out);
  if (ferror(in) || ferror(out))
    do {
      inflateEnd(&strm);
      *err = aprintf("i/o error: %s", strerror((*__errno_location())));
      return 1;
    } while (0);
  *err = ((void *)0);
  return 0;
}

abbrev «gzip_normalize» := sourceTU_fn_gzip_normalize

#[unproved]
c_fn int main(void) {
  ;
  ;
  char * err;
  int ret = gzip_normalize(stdin, stdout, &err);
  if (ret)
    fprintf(stderr, "gznorm error: %s\x0a", err);
  free(err);
  return ret;
}

abbrev «main» := sourceTU_fn_main

c_tu_end sourceTU

end Zlib.Code.examples.Gznorm
