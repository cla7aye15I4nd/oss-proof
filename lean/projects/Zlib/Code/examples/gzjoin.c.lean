import C99.DSL

/- gzjoin -- command to join gzip files into one gzip file

  Copyright (C) 2004, 2005, 2012 Mark Adler, all rights reserved
  version 1.2, 14 Aug 2012

  This software is provided 'as-is', without any express or implied
  warranty.  In no event will the author be held liable for any damages
  arising from the use of this software.

  Permission is granted to anyone to use this software for any purpose,
  including commercial applications, and to alter it and redistribute it
  freely, subject to the following restrictions:

  1. The origin of this software must not be misrepresented; you must not
     claim that you wrote the original software. If you use this software
     in a product, an acknowledgment in the product documentation would be
     appreciated but is not required.
  2. Altered source versions must be plainly marked as such, and must not be
     misrepresented as being the original software.
  3. This notice may not be removed or altered from any source distribution.

  Mark Adler    madler@alumni.caltech.edu
 -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Zlib.Examples.gzjoin

open C99

c_tu_begin sourceTU "examples/gzjoin.c"


c_typedef unsigned long size_t;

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

c_typedef __off_t off_t;

c_typedef __ssize_t ssize_t;

c_global extern FILE * stdout;

c_global extern FILE * stderr;

c_pp "extern int fprintf(FILE *restrict, const char *restrict, ...) __attribute__((nonnull(1)));"
c_proto extern int fprintf(FILE * __stream, const char * __format, ...);

c_pp "extern int putc(int, FILE *) __attribute__((nonnull(2)));"
c_proto extern int putc(int __c, FILE * __stream);

c_pp "extern int fputs(const char *restrict, FILE *restrict) __attribute__((nonnull(2)));"
c_proto extern int fputs(const char * __s, FILE * __stream);

c_pp "extern unsigned long fwrite(const void *restrict, size_t, size_t, FILE *restrict) __attribute__((nonnull(4)));"
c_proto extern unsigned long fwrite(const void * __ptr, size_t __size, size_t __n, FILE * __s);

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_pp "extern void exit(int) __attribute__((nothrow, noreturn));"
c_proto extern void exit(int __status);

c_pp "extern int open(const char *, int, ...) __attribute__((nonnull(1)));"
c_proto extern int open(const char * __file, int __oflag, ...);

c_pp "extern __off_t lseek(int, __off_t, int) __attribute__((nothrow));"
c_proto extern __off_t lseek(int __fd, __off_t __offset, int __whence);

c_proto extern int close(int __fd);

c_proto extern ssize_t read(int __fd, void * __buf, size_t __nbytes);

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

c_proto extern uLong crc32(uLong crc, const Bytef * buf, uInt len);

c_proto extern int inflateInit2_(z_streamp strm, int windowBits, const char * version, int stream_size);

c_proto extern uLong crc32_combine(uLong arg0, uLong arg1, off_t arg2);

c_fn static int bail(char * why1, char * why2) {
  fprintf(stderr, "gzjoin error: %s%s, output incomplete\x0a", why1, why2);
  exit(1);
  return 0;
}

c_typedef struct {
  char * name;
  int fd;
  unsigned int left;
  unsigned char * next;
  unsigned char * buf;
} bin;

c_fn static void bclose(bin * in) {
  if (in != ((void *)0)) {
    if (in->fd != -1)
      close(in->fd);
    if (in->buf != ((void *)0))
      free(in->buf);
    free(in);
  }
}

c_fn static bin * bopen(char * name) {
  bin * in;
  in = malloc((sizeof(bin)));
  if (in == ((void *)0))
    return ((void *)0);
  in->buf = malloc(32768);
  in->fd = open(name, 0, 0);
  if (in->buf == ((void *)0) || in->fd == -1) {
    bclose(in);
    return ((void *)0);
  }
  in->left = 0;
  in->next = in->buf;
  in->name = name;
  return in;
}

c_fn static int bload(bin * in) {
  long len;
  if (in == ((void *)0))
    return -1;
  if (in->left != 0)
    return 0;
  in->next = in->buf;
  do {
    len = (long)read(in->fd, in->buf + in->left, 32768 - in->left);
    if (len < 0)
      return -1;
    in->left += (unsigned int)len;
  } while (len != 0 && in->left < 32768);
  return len == 0 ? 1 : 0;
}

c_fn static unsigned long bget4(bin * in) {
  unsigned long val;
  val = (in->left ? 0 : bload(in), in->left ? (in->left.-, *(in->next)++) : bail("unexpected end of file on ", in->name));
  val += (unsigned long)((in->left ? 0 : bload(in), in->left ? (in->left.-, *(in->next)++) : bail("unexpected end of file on ", in->name))) << 8;
  val += (unsigned long)((in->left ? 0 : bload(in), in->left ? (in->left.-, *(in->next)++) : bail("unexpected end of file on ", in->name))) << 16;
  val += (unsigned long)((in->left ? 0 : bload(in), in->left ? (in->left.-, *(in->next)++) : bail("unexpected end of file on ", in->name))) << 24;
  return val;
}

c_fn static void bskip(bin * in, unsigned int skip) {
  if (in == ((void *)0))
    return;
  if (skip <= in->left) {
    in->left -= skip;
    in->next += skip;
    return;
  }
  skip -= in->left;
  in->left = 0;
  if (skip > 32768) {
    unsigned int left;
    left = skip & (32768 - 1);
    if (left == 0) {
      lseek(in->fd, skip - 1, 1);
      if (read(in->fd, in->buf, 1) != 1)
        bail("unexpected end of file on ", in->name);
      return;
    }
    lseek(in->fd, skip - left, 1);
    skip = left;
  }
  bload(in);
  if (skip > in->left)
    bail("unexpected end of file on ", in->name);
  in->left -= skip;
  in->next += skip;
}

c_fn static void gzhead(bin * in) {
  int flags;
  if ((in->left ? 0 : bload(in), in->left ? (in->left.-, *(in->next)++) : bail("unexpected end of file on ", in->name)) != 31 || (in->left ? 0 : bload(in), in->left ? (in->left.-, *(in->next)++) : bail("unexpected end of file on ", in->name)) != 139 || (in->left ? 0 : bload(in), in->left ? (in->left.-, *(in->next)++) : bail("unexpected end of file on ", in->name)) != 8)
    bail(in->name, " is not a valid gzip file");
  flags = (in->left ? 0 : bload(in), in->left ? (in->left.-, *(in->next)++) : bail("unexpected end of file on ", in->name));
  if ((flags & 224) != 0)
    bail("unknown reserved bits set in ", in->name);
  bskip(in, 6);
  if (flags & 4) {
    unsigned int len;
    len = (in->left ? 0 : bload(in), in->left ? (in->left.-, *(in->next)++) : bail("unexpected end of file on ", in->name));
    len += (unsigned int)((in->left ? 0 : bload(in), in->left ? (in->left.-, *(in->next)++) : bail("unexpected end of file on ", in->name))) << 8;
    bskip(in, len);
  }
  if (flags & 8)
    while ((in->left ? 0 : bload(in), in->left ? (in->left.-, *(in->next)++) : bail("unexpected end of file on ", in->name)) != 0)
      ;
  if (flags & 16)
    while ((in->left ? 0 : bload(in), in->left ? (in->left.-, *(in->next)++) : bail("unexpected end of file on ", in->name)) != 0)
      ;
  if (flags & 2)
    bskip(in, 2);
}

c_fn static void put4(unsigned long val, FILE * out) {
  putc(val & 255, out);
  putc((val >> 8) & 255, out);
  putc((val >> 16) & 255, out);
  putc((val >> 24) & 255, out);
}

c_fn static void zpull(z_streamp strm, bin * in) {
  if (in->left == 0)
    bload(in);
  if (in->left == 0)
    bail("unexpected end of file on ", in->name);
  strm->avail_in = in->left;
  strm->next_in = in->next;
}

c_fn static void gzinit(unsigned long * crc, unsigned long * tot, FILE * out) {
  fwrite(__c_bytes "1f8b08000000000000ff", 1, 10, out);
  *crc = crc32(0L, 0, 0);
  *tot = 0;
}

c_fn static void gzcopy(char * name, int clr, unsigned long * crc, unsigned long * tot, FILE * out) {
  int ret;
  int pos;
  int last;
  bin * in;
  unsigned char * start;
  unsigned char * junk;
  off_t len;
  z_stream strm;
  in = bopen(name);
  if (in == ((void *)0))
    bail("could not open ", name);
  gzhead(in);
  junk = malloc(32768);
  strm.zalloc = 0;
  strm.zfree = 0;
  strm.opaque = 0;
  strm.avail_in = 0;
  strm.next_in = 0;
  ret = inflateInit2_((&strm), (-15), "1.4.0.1-motley", (int)(sizeof(z_stream)));
  if (junk == ((void *)0) || ret != 0)
    bail("out of memory", "");
  len = 0;
  zpull(&strm, in);
  start = in->next;
  last = start[0] & 1;
  if (last && clr)
    start[0] &= ~1;
  strm.avail_out = 0;
  for (; ; ) {
    if (strm.avail_in == 0 && strm.avail_out != 0) {
      fwrite(start, 1, strm.next_in - start, out);
      start = in->buf;
      in->left = 0;
      zpull(&strm, in);
    }
    strm.avail_out = 32768;
    strm.next_out = junk;
    ret = inflate(&strm, 5);
    switch (ret) {
    case (-4):
      bail("out of memory", "");
    case (-3):
      bail("invalid compressed data in ", in->name);
    }
    len += 32768 - strm.avail_out;
    if (strm.data_type & 128) {
      if (last)
        break;
      pos = strm.data_type & 7;
      if (pos != 0) {
        pos = 256 >> pos;
        last = strm.next_in[-1] & pos;
        if (last && clr)
          in->buf[strm.next_in - in->buf - 1] &= ~pos;
      } else {
        if (strm.avail_in == 0) {
          fwrite(start, 1, strm.next_in - start, out);
          start = in->buf;
          in->left = 0;
          zpull(&strm, in);
        }
        last = strm.next_in[0] & 1;
        if (last && clr)
          in->buf[strm.next_in - in->buf] &= ~1;
      }
    }
  }
  in->left = strm.avail_in;
  in->next = in->buf + (strm.next_in - in->buf);
  pos = strm.data_type & 7;
  fwrite(start, 1, in->next - start - 1, out);
  last = in->next[-1];
  if (pos == 0 || !clr)
    putc(last, out);
  else {
    last &= ((256 >> pos) - 1);
    if (pos & 1) {
      putc(last, out);
      if (pos == 1)
        putc(0, out);
      fwrite(__c_bytes "0000ffff", 1, 4, out);
    } else {
      switch (pos) {
      case 6:
        putc(last | 8, out);
      last = 0;
      case 4:
        putc(last | 32, out);
      last = 0;
      case 2:
        putc(last | 128, out);
      putc(0, out);
      }
    }
  }
  *crc = crc32_combine(*crc, bget4(in), len);
  *tot += (unsigned long)len;
  inflateEnd(&strm);
  free(junk);
  bclose(in);
  if (!clr) {
    put4(*crc, out);
    put4(*tot, out);
  }
}

c_fn int main(int argc, char * * argv) {
  unsigned long crc;
  unsigned long tot;
  argc.-;
  argv++;
  if (argc == 0) {
    fputs("gzjoin usage: gzjoin f1.gz [f2.gz [f3.gz ...]] > fjoin.gz\x0a", stderr);
    return 0;
  }
  gzinit(&crc, &tot, stdout);
  while (argc.-)
    gzcopy(*argv++, argc, &crc, &tot, stdout);
  return 0;
}

c_tu_end sourceTU

end Zlib.Examples.gzjoin
