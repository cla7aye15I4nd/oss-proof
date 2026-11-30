-- upstream-unit: zlib-tools examples/gun.c
import C99.DSL.Code
import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Zlib.Code.examples.Gun

open C99

c_tu_begin sourceTU "gun.c"


c_typedef unsigned long size_t;

c_typedef unsigned long __uint64_t;

c_typedef unsigned long __dev_t;

c_typedef unsigned int __uid_t;

c_typedef unsigned int __gid_t;

c_typedef unsigned long __ino_t;

c_typedef unsigned int __mode_t;

c_typedef unsigned long __nlink_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_typedef long __time_t;

c_typedef long __blksize_t;

c_typedef long __blkcnt_t;

c_typedef long __ssize_t;

c_typedef long __syscall_slong_t;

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

c_typedef __ssize_t ssize_t;

c_global extern FILE * stderr;

c_pp "extern int fprintf(FILE *restrict, const char *restrict, ...) __attribute__((nonnull(1)));"
c_proto extern int fprintf(FILE * __stream, const char * __format, ...);

c_struct timespec {
  __time_t tv_sec;
  __syscall_slong_t tv_nsec;
};

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_pp "extern char * strerror(int) __attribute__((nothrow));"
c_proto extern char * strerror(int __errnum);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_struct stat {
  __dev_t st_dev;
  __ino_t st_ino;
  __nlink_t st_nlink;
  __mode_t st_mode;
  __uid_t st_uid;
  __gid_t st_gid;
  int __pad0;
  __dev_t st_rdev;
  __off_t st_size;
  __blksize_t st_blksize;
  __blkcnt_t st_blocks;
  struct timespec st_atim;
  struct timespec st_mtim;
  struct timespec st_ctim;
  __syscall_slong_t __glibc_reserved[3];
};

c_pp "extern int open(const char *, int, ...) __attribute__((nonnull(1)));"
c_proto extern int open(const char * __file, int __oflag, ...);

c_proto extern int close(int __fd);

c_proto extern ssize_t read(int __fd, void * __buf, size_t __nbytes);

c_proto extern ssize_t write(int __fd, const void * __buf, size_t __n);

c_pp "extern int chown(const char *, __uid_t, __gid_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern int chown(const char * __file, __uid_t __owner, __gid_t __group);

c_pp "extern int unlink(const char *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int unlink(const char * __name);

c_pp "extern int stat(const char *restrict, struct stat *restrict) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern int stat(const char * __file, struct stat * __buf);

c_pp "extern int chmod(const char *, __mode_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern int chmod(const char * __file, __mode_t __mode);

c_struct utimbuf {
  __time_t actime;
  __time_t modtime;
};

c_pp "extern int utime(const char *, const struct utimbuf *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int utime(const char * __file, const struct utimbuf * __file_times);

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

c_typedef unsigned int (*in_func)(void *, unsigned char * *);

c_typedef int (*out_func)(void *, unsigned char *, unsigned int);

c_proto extern int inflateBack(z_streamp strm, in_func in, void * in_desc, out_func out, void * out_desc);

c_proto extern int inflateBackEnd(z_streamp strm);

c_proto extern uLong crc32(uLong crc, const Bytef * buf, uInt len);

c_proto extern int inflateBackInit_(z_streamp strm, int windowBits, unsigned char * window, const char * version, int stream_size);

c_struct ind {
  int infile;
  unsigned char * inbuf;
};

#[unproved]
c_fn static unsigned int in(void * in_desc, unsigned char * * buf) {
  int ret;
  unsigned int len;
  unsigned char * next;
  struct ind * me = (struct ind *)in_desc;
  next = me->inbuf;
  *buf = next;
  len = 0;
  do {
    ret = 16384;
    if ((unsigned int)ret > 32768U - len)
      ret = (int)(32768U - len);
    ret = (int)read(me->infile, next, ret);
    if (ret == -1) {
      len = 0;
      break;
    }
    next += ret;
    len += ret;
  } while (ret != 0 && len < 32768U);
  return len;
}

abbrev «in» := sourceTU_fn_in

c_struct outd {
  int outfile;
  int check;
  unsigned long crc;
  unsigned long total;
};

#[unproved]
c_fn static int out(void * out_desc, unsigned char * buf, unsigned int len) {
  int ret;
  struct outd * me = (struct outd *)out_desc;
  if (me->check) {
    me->crc = crc32(me->crc, buf, len);
    me->total += len;
  }
  if (me->outfile != -1)
    do {
      ret = 16384;
      if ((unsigned int)ret > len)
        ret = (int)len;
      ret = (int)write(me->outfile, buf, ret);
      if (ret == -1)
        return 1;
      buf += ret;
      len -= ret;
    } while (len != 0);
  return 0;
}

abbrev «out» := sourceTU_fn_out

c_global unsigned char inbuf[32768];

c_global unsigned char outbuf[32768];

c_global unsigned short prefix[65536];

c_global unsigned char suffix[65536];

c_global unsigned char match[65282];

#[unproved]
c_fn static int lunpipe(unsigned int have, unsigned char * next, struct ind * indp, int outfile, z_stream * strm) {
  int last;
  unsigned int chunk;
  int left;
  unsigned int rem;
  int bits;
  unsigned int code;
  unsigned int mask;
  int max;
  unsigned int flags;
  unsigned int end;
  unsigned int temp;
  unsigned int prev;
  unsigned int final;
  unsigned int stack;
  unsigned int outcnt;
  struct outd outd;
  unsigned char * p;
  outd.outfile = outfile;
  outd.check = 0;
  flags = (have ? 0 : (have = in(indp, &next)), last = have ? (have.-, (int)(*next++)) : -1);
  if (last == -1)
    return (-5);
  if (flags & 96) {
    strm->msg = (char *)"unknown lzw flags set";
    return (-3);
  }
  max = flags & 31;
  if (max < 9 || max > 16) {
    strm->msg = (char *)"lzw bits out of range";
    return (-3);
  }
  if (max == 9)
    max = 10;
  flags &= 128;
  bits = 9;
  mask = 511;
  end = flags ? 256 : 255;
  if ((have ? 0 : (have = in(indp, &next)), last = have ? (have.-, (int)(*next++)) : -1) == -1)
    return 0;
  final = prev = (unsigned int)last;
  if ((have ? 0 : (have = in(indp, &next)), last = have ? (have.-, (int)(*next++)) : -1) == -1)
    return (-5);
  if (last & 1) {
    strm->msg = (char *)"invalid lzw code";
    return (-3);
  }
  rem = (unsigned int)last >> 1;
  left = 7;
  chunk = bits - 2;
  outbuf[0] = (unsigned char)final;
  outcnt = 1;
  stack = 0;
  for (; ; ) {
    if (end >= mask && bits < max) {
      do {
        left = 0;
        rem = 0;
        if (chunk > have) {
          chunk -= have;
          have = 0;
          if ((have ? 0 : (have = in(indp, &next)), last = have ? (have.-, (int)(*next++)) : -1) == -1)
            break;
          chunk.-;
          if (chunk > have) {
            chunk = have = 0;
            break;
          }
        }
        have -= chunk;
        next += chunk;
        chunk = 0;
      } while (0);
      bits++;
      mask <<= 1;
      mask++;
    }
    if (chunk == 0)
      chunk = bits;
    code = rem;
    if ((have ? 0 : (have = in(indp, &next)), last = have ? (have.-, (int)(*next++)) : -1) == -1) {
      if (outcnt && out(&outd, outbuf, outcnt)) {
        strm->next_in = outbuf;
        return (-5);
      }
      return 0;
    }
    code += (unsigned int)last << left;
    left += 8;
    chunk.-;
    if (bits > left) {
      if ((have ? 0 : (have = in(indp, &next)), last = have ? (have.-, (int)(*next++)) : -1) == -1)
        return (-5);
      code += (unsigned int)last << left;
      left += 8;
      chunk.-;
    }
    code &= mask;
    left -= bits;
    rem = (unsigned int)last >> (8 - left);
    if (code == 256 && flags) {
      do {
        left = 0;
        rem = 0;
        if (chunk > have) {
          chunk -= have;
          have = 0;
          if ((have ? 0 : (have = in(indp, &next)), last = have ? (have.-, (int)(*next++)) : -1) == -1)
            break;
          chunk.-;
          if (chunk > have) {
            chunk = have = 0;
            break;
          }
        }
        have -= chunk;
        next += chunk;
        chunk = 0;
      } while (0);
      bits = 9;
      mask = 511;
      end = 255;
      continue;
    }
    temp = code;
    if (code > end) {
      if (code != end + 1 || prev > end) {
        strm->msg = (char *)"invalid lzw code";
        return (-3);
      }
      match[stack++] = (unsigned char)final;
      code = prev;
    }
    p = match + stack;
    while (code >= 256) {
      *p++ = suffix[code];
      code = prefix[code];
    }
    stack = p - match;
    match[stack++] = (unsigned char)code;
    final = code;
    if (end < mask) {
      end++;
      prefix[end] = (unsigned short)prev;
      suffix[end] = (unsigned char)final;
    }
    prev = temp;
    while (stack > 32768U - outcnt) {
      while (outcnt < 32768U)
        outbuf[outcnt++] = match[.-stack];
      if (out(&outd, outbuf, outcnt)) {
        strm->next_in = outbuf;
        return (-5);
      }
      outcnt = 0;
    }
    p = match + stack;
    do {
      outbuf[outcnt++] = *.-p;
    } while (p > match);
    stack = 0;
  }
}

abbrev «lunpipe» := sourceTU_fn_lunpipe

#[unproved]
c_fn static int gunpipe(z_stream * strm, int infile, int outfile) {
  int ret;
  int first;
  int last;
  unsigned int have;
  unsigned int flags;
  unsigned int len;
  unsigned char * next = ((void *)0);
  struct ind ind;
  struct ind * indp;
  struct outd outd;
  ind.infile = infile;
  ind.inbuf = inbuf;
  indp = &ind;
  have = 0;
  first = 1;
  strm->next_in = 0;
  for (; ; ) {
    if ((have ? 0 : (have = in(indp, &next)), last = have ? (have.-, (int)(*next++)) : -1) == -1) {
      ret = 0;
      break;
    }
    if (last != 31 || ((have ? 0 : (have = in(indp, &next)), last = have ? (have.-, (int)(*next++)) : -1) != 139 && last != 157)) {
      strm->msg = (char *)"incorrect header check";
      ret = first ? (-3) : (-1);
      break;
    }
    first = 0;
    if (last == 157) {
      ret = lunpipe(have, next, indp, outfile, strm);
      break;
    }
    ret = (-5);
    if ((have ? 0 : (have = in(indp, &next)), last = have ? (have.-, (int)(*next++)) : -1) != 8) {
      if (last == -1)
        break;
      strm->msg = (char *)"unknown compression method";
      ret = (-3);
      break;
    }
    flags = (have ? 0 : (have = in(indp, &next)), last = have ? (have.-, (int)(*next++)) : -1);
    (have ? 0 : (have = in(indp, &next)), last = have ? (have.-, (int)(*next++)) : -1);
    (have ? 0 : (have = in(indp, &next)), last = have ? (have.-, (int)(*next++)) : -1);
    (have ? 0 : (have = in(indp, &next)), last = have ? (have.-, (int)(*next++)) : -1);
    (have ? 0 : (have = in(indp, &next)), last = have ? (have.-, (int)(*next++)) : -1);
    (have ? 0 : (have = in(indp, &next)), last = have ? (have.-, (int)(*next++)) : -1);
    (have ? 0 : (have = in(indp, &next)), last = have ? (have.-, (int)(*next++)) : -1);
    if (last == -1)
      break;
    if (flags & 224) {
      strm->msg = (char *)"unknown header flags set";
      ret = (-3);
      break;
    }
    if (flags & 4) {
      len = (have ? 0 : (have = in(indp, &next)), last = have ? (have.-, (int)(*next++)) : -1);
      len += (unsigned int)((have ? 0 : (have = in(indp, &next)), last = have ? (have.-, (int)(*next++)) : -1)) << 8;
      if (last == -1)
        break;
      while (len > have) {
        len -= have;
        have = 0;
        if ((have ? 0 : (have = in(indp, &next)), last = have ? (have.-, (int)(*next++)) : -1) == -1)
          break;
        len.-;
      }
      if (last == -1)
        break;
      have -= len;
      next += len;
    }
    if (flags & 8)
      while ((have ? 0 : (have = in(indp, &next)), last = have ? (have.-, (int)(*next++)) : -1) != 0 && last != -1)
        ;
    if (flags & 16)
      while ((have ? 0 : (have = in(indp, &next)), last = have ? (have.-, (int)(*next++)) : -1) != 0 && last != -1)
        ;
    if (flags & 2) {
      (have ? 0 : (have = in(indp, &next)), last = have ? (have.-, (int)(*next++)) : -1);
      (have ? 0 : (have = in(indp, &next)), last = have ? (have.-, (int)(*next++)) : -1);
    }
    if (last == -1)
      break;
    outd.outfile = outfile;
    outd.check = 1;
    outd.crc = crc32(0L, 0, 0);
    outd.total = 0;
    strm->next_in = next;
    strm->avail_in = have;
    ret = inflateBack(strm, in, indp, out, &outd);
    if (ret != 1)
      break;
    next = strm->next_in;
    have = strm->avail_in;
    strm->next_in = 0;
    ret = (-5);
    if ((have ? 0 : (have = in(indp, &next)), last = have ? (have.-, (int)(*next++)) : -1) != (int)(outd.crc & 255) || (have ? 0 : (have = in(indp, &next)), last = have ? (have.-, (int)(*next++)) : -1) != (int)((outd.crc >> 8) & 255) || (have ? 0 : (have = in(indp, &next)), last = have ? (have.-, (int)(*next++)) : -1) != (int)((outd.crc >> 16) & 255) || (have ? 0 : (have = in(indp, &next)), last = have ? (have.-, (int)(*next++)) : -1) != (int)((outd.crc >> 24) & 255)) {
      if (last != -1) {
        strm->msg = (char *)"incorrect data check";
        ret = (-3);
      }
      break;
    }
    if ((have ? 0 : (have = in(indp, &next)), last = have ? (have.-, (int)(*next++)) : -1) != (int)(outd.total & 255) || (have ? 0 : (have = in(indp, &next)), last = have ? (have.-, (int)(*next++)) : -1) != (int)((outd.total >> 8) & 255) || (have ? 0 : (have = in(indp, &next)), last = have ? (have.-, (int)(*next++)) : -1) != (int)((outd.total >> 16) & 255) || (have ? 0 : (have = in(indp, &next)), last = have ? (have.-, (int)(*next++)) : -1) != (int)((outd.total >> 24) & 255)) {
      if (last != -1) {
        strm->msg = (char *)"incorrect length check";
        ret = (-3);
      }
      break;
    }
  }
  return ret;
}

abbrev «gunpipe» := sourceTU_fn_gunpipe

#[unproved]
c_fn static void copymeta(char * from, char * to) {
  struct stat was;
  struct utimbuf when;
  if (stat(from, &was) != 0 || (was.st_mode & 61440) != 32768)
    return;
  (void)chmod(to, was.st_mode & 4095);
  (void)chown(to, was.st_uid, was.st_gid);
  when.actime = was.st_atim.tv_sec;
  when.modtime = was.st_mtim.tv_sec;
  (void)utime(to, &when);
}

abbrev «copymeta» := sourceTU_fn_copymeta

#[unproved]
c_fn static int gunzip(z_stream * strm, char * inname, char * outname, int test) {
  int ret;
  int infile;
  int outfile;
  if (inname == ((void *)0) || *inname == 0) {
    inname = "-";
    infile = 0;
  } else {
    infile = open(inname, 0, 0);
    if (infile == -1) {
      fprintf(stderr, "gun cannot open %s\x0a", inname);
      return 0;
    }
  }
  if (test)
    outfile = -1;
  else
    if (outname == ((void *)0) || *outname == 0) {
      outname = "-";
      outfile = 1;
    } else {
      outfile = open(outname, 64 | 512 | 1, 438);
      if (outfile == -1) {
        close(infile);
        fprintf(stderr, "gun cannot create %s\x0a", outname);
        return 0;
      }
    }
  (*__errno_location()) = 0;
  ret = gunpipe(strm, infile, outfile);
  if (outfile > 2)
    close(outfile);
  if (infile > 2)
    close(infile);
  switch (ret) {
  case 0:
  case (-1):
    if (infile > 2 && outfile > 2) {
      copymeta(inname, outname);
      unlink(inname);
    }
  if (ret == (-1))
    fprintf(stderr, "gun warning: trailing garbage ignored in %s\x0a", inname);
  break;
  case (-3):
    if (outfile > 2)
      unlink(outname);
  fprintf(stderr, "gun data error on %s: %s\x0a", inname, strm->msg);
  break;
  case (-4):
    if (outfile > 2)
      unlink(outname);
  fprintf(stderr, "gun out of memory error--aborting\x0a");
  return 1;
  case (-5):
    if (outfile > 2)
      unlink(outname);
  if (strm->next_in != 0) {
    fprintf(stderr, "gun write error on %s: %s\x0a", outname, strerror((*__errno_location())));
  } else
    if ((*__errno_location())) {
      fprintf(stderr, "gun read error on %s: %s\x0a", inname, strerror((*__errno_location())));
    } else {
      fprintf(stderr, "gun unexpected end of file on %s\x0a", inname);
    }
  break;
  default:
    if (outfile > 2)
      unlink(outname);
  fprintf(stderr, "gun internal error--aborting\x0a");
  return 1;
  }
  return 0;
}

abbrev «gunzip» := sourceTU_fn_gunzip

#[unproved]
c_fn int main(int argc, char * * argv) {
  int ret;
  int len;
  int test;
  char * outname;
  unsigned char * window;
  z_stream strm;
  window = match;
  strm.zalloc = 0;
  strm.zfree = 0;
  strm.opaque = 0;
  ret = inflateBackInit_((&strm), (15), (window), "1.4.0.1-motley", (int)(sizeof(z_stream)));
  if (ret != 0) {
    fprintf(stderr, "gun out of memory error--aborting\x0a");
    return 1;
  }
  argc.-;
  argv++;
  test = 0;
  if (argc && strcmp(*argv, "-h") == 0) {
    fprintf(stderr, "gun 1.6 (17 Jan 2010)\x0a");
    fprintf(stderr, "Copyright (C) 2003-2010 Mark Adler\x0a");
    fprintf(stderr, "usage: gun [-t] [file1.gz [file2.Z ...]]\x0a");
    return 0;
  }
  if (argc && strcmp(*argv, "-t") == 0) {
    test = 1;
    argc.-;
    argv++;
  }
  if (argc)
    do {
      if (test)
        outname = ((void *)0);
      else {
        len = (int)strlen(*argv);
        if (strcmp(*argv + len - 3, ".gz") == 0 || strcmp(*argv + len - 3, "-gz") == 0)
          len -= 3;
        else
          if (strcmp(*argv + len - 2, ".z") == 0 || strcmp(*argv + len - 2, "-z") == 0 || strcmp(*argv + len - 2, "_z") == 0 || strcmp(*argv + len - 2, ".Z") == 0)
            len -= 2;
          else {
            fprintf(stderr, "gun error: no gz type on %s--skipping\x0a", *argv);
            continue;
          }
        outname = malloc(len + 1);
        if (outname == ((void *)0)) {
          fprintf(stderr, "gun out of memory error--aborting\x0a");
          ret = 1;
          break;
        }
        memcpy(outname, *argv, len);
        outname[len] = 0;
      }
      ret = gunzip(&strm, *argv, outname, test);
      if (outname != ((void *)0))
        free(outname);
      if (ret)
        break;
    } while (argv++, .-argc);
  else
    ret = gunzip(&strm, ((void *)0), ((void *)0), test);
  inflateBackEnd(&strm);
  return ret;
}

abbrev «main» := sourceTU_fn_main

c_tu_end sourceTU

end Zlib.Code.examples.Gun
