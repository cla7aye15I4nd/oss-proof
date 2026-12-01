import C99.DSL

/- gzappend -- command to append to a gzip file

  Copyright (C) 2003, 2012 Mark Adler, all rights reserved
  version 1.2, 11 Oct 2012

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

namespace Zlib.Examples.gzappend

open C99

c_tu_begin sourceTU "examples/gzappend.c"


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

c_global extern FILE * stderr;

c_pp "extern int fprintf(FILE *restrict, const char *restrict, ...) __attribute__((nonnull(1)));"
c_proto extern int fprintf(FILE * __stream, const char * __format, ...);

c_proto extern int printf(const char * __format, ...);

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_pp "extern void exit(int) __attribute__((nothrow, noreturn));"
c_proto extern void exit(int __status);

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

c_pp "extern int open(const char *, int, ...) __attribute__((nonnull(1)));"
c_proto extern int open(const char * __file, int __oflag, ...);

c_pp "extern __off_t lseek(int, __off_t, int) __attribute__((nothrow));"
c_proto extern __off_t lseek(int __fd, __off_t __offset, int __whence);

c_proto extern int close(int __fd);

c_proto extern ssize_t read(int __fd, void * __buf, size_t __nbytes);

c_proto extern ssize_t write(int __fd, const void * __buf, size_t __n);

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

c_proto extern int deflateSetDictionary(z_streamp strm, const Bytef * dictionary, uInt dictLength);

c_proto extern int deflatePrime(z_streamp strm, int bits, int value);

c_proto extern uLong crc32(uLong crc, const Bytef * buf, uInt len);

c_proto extern int deflateInit2_(z_streamp strm, int level, int method, int windowBits, int memLevel, int strategy, const char * version, int stream_size);

c_proto extern int inflateInit2_(z_streamp strm, int windowBits, const char * version, int stream_size);

c_fn static void bye(char * msg1, char * msg2) {
  fprintf(stderr, "gzappend error: %s%s\x0a", msg1, msg2);
  exit(1);
}

c_fn static unsigned int gcd(unsigned int a, unsigned int b) {
  unsigned int c;
  while (a && b)
    if (a > b) {
      c = b;
      while (a - c >= c)
        c <<= 1;
      a -= c;
    } else {
      c = a;
      while (b - c >= c)
        c <<= 1;
      b -= c;
    }
  return a + b;
}

c_fn static void rotate(unsigned char * list, unsigned int len, unsigned int rot) {
  unsigned char tmp;
  unsigned int cycles;
  unsigned char * start;
  unsigned char * last;
  unsigned char * to;
  unsigned char * from;
  if (len < 2)
    return;
  if (rot >= len)
    rot %= len;
  if (rot == 0)
    return;
  last = list + (len - 1);
  if (rot == 1) {
    tmp = *list;
    memmove(list, list + 1, len - 1);
    *last = tmp;
    return;
  }
  if (rot == len - 1) {
    tmp = *last;
    memmove(list + 1, list, len - 1);
    *list = tmp;
    return;
  }
  cycles = gcd(len, rot);
  do {
    start = from = list + cycles;
    tmp = *from;
    for (; ; ) {
      to = from;
      from += rot;
      if (from > last)
        from -= len;
      if (from == start)
        break;
      *to = *from;
    }
    *to = tmp;
  } while (.-cycles);
}

c_typedef struct {
  int fd;
  int size;
  unsigned int left;
  unsigned char * buf;
  unsigned char * next;
  char * name;
} file;

c_fn static int readin(file * in) {
  int len;
  len = read(in->fd, in->buf, 1 << in->size);
  if (len == -1)
    bye("error reading ", in->name);
  in->left = (unsigned int)len;
  in->next = in->buf;
  return len;
}

c_fn static int readmore(file * in) {
  if (readin(in) == 0)
    bye("unexpected end of ", in->name);
  return 0;
}

c_fn static void skip(file * in, unsigned int n) {
  unsigned int bypass;
  if (n > in->left) {
    n -= in->left;
    bypass = n & ~((1U << in->size) - 1);
    if (bypass) {
      if (lseek(in->fd, (off_t)bypass, 1) == -1)
        bye("seeking ", in->name);
      n -= bypass;
    }
    readmore(in);
    if (n > in->left)
      bye("unexpected end of ", in->name);
  }
  in->left -= n;
  in->next += n;
}

c_fn unsigned long read4(file * in) {
  unsigned long val;
  val = (in->left == 0 ? readmore(in) : 0, in->left.-, *(in->next)++);
  val += (unsigned int)(in->left == 0 ? readmore(in) : 0, in->left.-, *(in->next)++) << 8;
  val += (unsigned long)(in->left == 0 ? readmore(in) : 0, in->left.-, *(in->next)++) << 16;
  val += (unsigned long)(in->left == 0 ? readmore(in) : 0, in->left.-, *(in->next)++) << 24;
  return val;
}

c_fn static void gzheader(file * in) {
  int flags;
  unsigned int n;
  if ((in->left == 0 ? readmore(in) : 0, in->left.-, *(in->next)++) != 31 || (in->left == 0 ? readmore(in) : 0, in->left.-, *(in->next)++) != 139)
    bye(in->name, " not a gzip file");
  if ((in->left == 0 ? readmore(in) : 0, in->left.-, *(in->next)++) != 8)
    bye("unknown compression method in", in->name);
  flags = (in->left == 0 ? readmore(in) : 0, in->left.-, *(in->next)++);
  if (flags & 224)
    bye("unknown header flags set in", in->name);
  skip(in, 6);
  if (flags & 4) {
    n = (in->left == 0 ? readmore(in) : 0, in->left.-, *(in->next)++);
    n += (unsigned int)((in->left == 0 ? readmore(in) : 0, in->left.-, *(in->next)++)) << 8;
    skip(in, n);
  }
  if (flags & 8)
    while ((in->left == 0 ? readmore(in) : 0, in->left.-, *(in->next)++) != 0)
      ;
  if (flags & 16)
    while ((in->left == 0 ? readmore(in) : 0, in->left.-, *(in->next)++) != 0)
      ;
  if (flags & 2)
    skip(in, 2);
}

c_fn static int gzscan(char * name, z_stream * strm, int level) {
  int ret;
  int lastbit;
  int left;
  int full;
  unsigned int have;
  unsigned long crc;
  unsigned long tot;
  unsigned char * window;
  off_t lastoff;
  off_t end;
  file gz;
  gz.name = name;
  gz.fd = open(name, 2, 0);
  if (gz.fd == -1)
    bye("cannot open ", name);
  gz.buf = malloc((1U << 14));
  if (gz.buf == ((void *)0))
    bye("out of memory", "");
  gz.size = 14;
  gz.left = 0;
  gzheader(&gz);
  window = malloc(32768U);
  if (window == ((void *)0))
    bye("out of memory", "");
  strm->zalloc = 0;
  strm->zfree = 0;
  strm->opaque = 0;
  ret = inflateInit2_((strm), (-15), "1.4.0.1-motley", (int)(sizeof(z_stream)));
  if (ret != 0)
    bye("out of memory", " or library mismatch");
  lastbit = 0;
  lastoff = lseek(gz.fd, 0L, 1) - gz.left;
  left = 0;
  strm->avail_in = gz.left;
  strm->next_in = gz.next;
  crc = crc32(0L, 0, 0);
  have = full = 0;
  do {
    if (strm->avail_in == 0) {
      readmore(&gz);
      strm->avail_in = gz.left;
      strm->next_in = gz.next;
    }
    strm->avail_out = 32768U - have;
    strm->next_out = window + have;
    ret = inflate(strm, 5);
    if (ret == (-2))
      bye("internal stream error!", "");
    if (ret == (-4))
      bye("out of memory", "");
    if (ret == (-3))
      bye("invalid compressed data--format violated in", name);
    crc = crc32(crc, window + have, 32768U - have - strm->avail_out);
    if (strm->avail_out)
      have = 32768U - strm->avail_out;
    else {
      have = 0;
      full = 1;
    }
    if (strm->data_type & 128) {
      if (strm->data_type & 64)
        left = strm->data_type & 31;
      else {
        lastbit = strm->data_type & 31;
        lastoff = lseek(gz.fd, 0L, 1) - strm->avail_in;
      }
    }
  } while (ret != 1);
  inflateEnd(strm);
  gz.left = strm->avail_in;
  gz.next = strm->next_in;
  end = lseek(gz.fd, 0L, 1) - gz.left;
  if (crc != read4(&gz))
    bye("invalid compressed data--crc mismatch in ", name);
  tot = strm->total_out;
  if ((tot & 4294967295UL) != read4(&gz))
    bye("invalid compressed data--length mismatch in", name);
  if (gz.left || readin(&gz))
    fprintf(stderr, "gzappend warning: junk at end of gzip file overwritten\x0a");
  lseek(gz.fd, lastoff - (lastbit != 0), 0);
  if (read(gz.fd, gz.buf, 1) != 1)
    bye("reading after seek on ", name);
  *gz.buf = (unsigned char)(*gz.buf ^ (1 << ((8 - lastbit) & 7)));
  lseek(gz.fd, -1L, 1);
  if (write(gz.fd, gz.buf, 1) != 1)
    bye("writing after seek to ", name);
  if (full) {
    rotate(window, 32768U, have);
    have = 32768U;
  }
  ret = deflateInit2_((strm), (level), (8), (-15), (8), (0), "1.4.0.1-motley", (int)(sizeof(z_stream)));
  if (ret != 0)
    bye("out of memory", "");
  deflateSetDictionary(strm, window, have);
  strm->adler = crc;
  strm->total_in = tot;
  if (left) {
    lseek(gz.fd, .-end, 0);
    if (read(gz.fd, gz.buf, 1) != 1)
      bye("reading after seek on ", name);
    deflatePrime(strm, 8 - left, *gz.buf);
  }
  lseek(gz.fd, end, 0);
  free(window);
  free(gz.buf);
  return gz.fd;
}

c_fn static void gztack(char * name, int gd, z_stream * strm, int last) {
  int fd;
  int len;
  int ret;
  unsigned int left;
  unsigned char * in;
  unsigned char * out;
  fd = 0;
  if (name != ((void *)0)) {
    fd = open(name, 0, 0);
    if (fd == -1)
      fprintf(stderr, "gzappend warning: %s not found, skipping ...\x0a", name);
  }
  in = malloc((1U << 14));
  out = malloc((1U << 14));
  if (in == ((void *)0) || out == ((void *)0))
    bye("out of memory", "");
  do {
    len = read(fd, in, (1U << 14));
    if (len == -1) {
      fprintf(stderr, "gzappend warning: error reading %s, skipping rest ...\x0a", name);
      len = 0;
    }
    strm->avail_in = (unsigned int)len;
    strm->next_in = in;
    if (len)
      strm->adler = crc32(strm->adler, in, (unsigned int)len);
    do {
      strm->avail_out = (1U << 14);
      strm->next_out = out;
      ret = deflate(strm, last && len == 0 ? 4 : 0);
      left = (1U << 14) - strm->avail_out;
      while (left) {
        len = write(gd, out + (1U << 14) - strm->avail_out - left, left);
        if (len == -1)
          bye("writing gzip file", "");
        left -= (unsigned int)len;
      }
    } while (strm->avail_out == 0 && ret != 1);
  } while (len != 0);
  if (last) {
    deflateEnd(strm);
    out[0] = (unsigned char)(strm->adler);
    out[1] = (unsigned char)(strm->adler >> 8);
    out[2] = (unsigned char)(strm->adler >> 16);
    out[3] = (unsigned char)(strm->adler >> 24);
    out[4] = (unsigned char)(strm->total_in);
    out[5] = (unsigned char)(strm->total_in >> 8);
    out[6] = (unsigned char)(strm->total_in >> 16);
    out[7] = (unsigned char)(strm->total_in >> 24);
    len = 8;
    do {
      ret = write(gd, out + 8 - len, len);
      if (ret == -1)
        bye("writing gzip file", "");
      len -= ret;
    } while (len);
    close(gd);
  }
  free(out);
  free(in);
  if (fd > 0)
    close(fd);
}

c_fn int main(int argc, char * * argv) {
  int gd;
  int level;
  z_stream strm;
  argc.-;
  argv++;
  if (*argv == ((void *)0)) {
    printf("gzappend 1.2 (11 Oct 2012) Copyright (C) 2003, 2012 Mark Adler\x0a");
    printf("usage: gzappend [-level] file.gz [ addthis [ andthis ... ]]\x0a");
    return 0;
  }
  level = (-1);
  if (argv[0][0] == '-') {
    if (argv[0][1] < '0' || argv[0][1] > '9' || argv[0][2] != 0)
      bye("invalid compression level", "");
    level = argv[0][1] - '0';
    if (*++argv == ((void *)0))
      bye("no gzip file name after options", "");
  }
  gd = gzscan(*argv++, &strm, level);
  if (*argv == ((void *)0))
    gztack(((void *)0), gd, &strm, 1);
  else
    do {
      gztack(*argv, gd, &strm, argv[1] == ((void *)0));
    } while (*++argv != ((void *)0));
  return 0;
}

c_tu_end sourceTU

end Zlib.Examples.gzappend
