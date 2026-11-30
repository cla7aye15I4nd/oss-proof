-- upstream-unit: zlib-tools examples/gzlog.c
import C99.DSL.Code
import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Zlib.Code.examples.Gzlog

open C99

c_tu_begin sourceTU "gzlog.c"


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

c_typedef long __suseconds_t;

c_typedef long __blksize_t;

c_typedef long __blkcnt_t;

c_typedef long __ssize_t;

c_typedef long __syscall_slong_t;

c_typedef __off_t off_t;

c_typedef __ssize_t ssize_t;

c_typedef __time_t time_t;

c_typedef unsigned long size_t;

c_typedef unsigned long ulong;

c_typedef unsigned int uint;

c_struct timeval {
  __time_t tv_sec;
  __suseconds_t tv_usec;
};

c_struct timespec {
  __time_t tv_sec;
  __syscall_slong_t tv_nsec;
};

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

c_pp "extern int rename(const char *, const char *) __attribute__((nothrow));"
c_proto extern int rename(const char * __old, const char * __new);

c_pp "extern int fclose(FILE *) __attribute__((nonnull(1)));"
c_proto extern int fclose(FILE * __stream);

c_pp "extern FILE * fopen(const char *restrict, const char *restrict) __attribute__((malloc));"
c_proto extern FILE * fopen(const char * __filename, const char * __modes);

c_pp "extern int fprintf(FILE *restrict, const char *restrict, ...) __attribute__((nonnull(1)));"
c_proto extern int fprintf(FILE * __stream, const char * __format, ...);

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern char * strcpy(char *restrict, const char *restrict) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern char * strcpy(char * __dest, const char * __src);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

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

c_pp "extern __off_t lseek(int, __off_t, int) __attribute__((nothrow));"
c_proto extern __off_t lseek(int __fd, __off_t __offset, int __whence);

c_proto extern int close(int __fd);

c_proto extern ssize_t read(int __fd, void * __buf, size_t __nbytes);

c_proto extern ssize_t write(int __fd, const void * __buf, size_t __n);

c_proto extern unsigned int sleep(unsigned int __seconds);

c_pp "extern int unlink(const char *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int unlink(const char * __name);

c_proto extern int fsync(int __fd);

c_pp "extern int ftruncate(int, __off_t) __attribute__((nothrow));"
c_proto extern int ftruncate(int __fd, __off_t __length);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_pp "extern time_t time(time_t *) __attribute__((nothrow));"
c_proto extern time_t time(time_t * __timer);

c_pp "extern char * ctime(const time_t *) __attribute__((nothrow));"
c_proto extern char * ctime(const time_t * __timer);

c_pp "extern int stat(const char *restrict, struct stat *restrict) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern int stat(const char * __file, struct stat * __buf);

c_pp "extern int utimes(const char *, const struct timeval *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int utimes(const char * __file, const struct timeval * __tvp);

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

c_proto extern int deflateSetDictionary(z_streamp strm, const Bytef * dictionary, uInt dictLength);

c_proto extern int deflatePrime(z_streamp strm, int bits, int value);

c_proto extern uLong crc32(uLong crc, const Bytef * buf, uInt len);

c_proto extern int deflateInit2_(z_streamp strm, int level, int method, int windowBits, int memLevel, int strategy, const char * version, int stream_size);

c_typedef void gzlog;

c_proto int gzlog_compress(gzlog * log);

c_typedef unsigned int uint;

c_typedef unsigned long ulong;

c_struct log {
  char id[4];
  int fd;
  char * path;
  char * end;
  off_t first;
  int back;
  uint stored;
  off_t last;
  ulong ccrc;
  ulong clen;
  ulong tcrc;
  ulong tlen;
  time_t lock;
};

c_global static unsigned char log_gzhead[16] = {
  31, 139, 8, 4, 0, 0, 0, 0,
  0, 255, 39, 0, 'a', 'p', 35, 0
};

c_global static unsigned char log_gzext[35] = {
  52, 0, 0, 0, 0, 0, 0, 0,
  52, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 5
};

c_global static unsigned char log_gzbody[13] = {
  1, 0, 0, 255, 255, 0, 0, 0,
  0, 0, 0, 0, 0
};

#[unproved]
c_fn static int log_lock(struct log * log) {
  int fd;
  struct stat st;
  strcpy(log->end, ".lock");
  while ((fd = open(log->path, 64 | 128, 420)) < 0) {
    if ((*__errno_location()) != 17)
      return -1;
    if (stat(log->path, &st) == 0 && time(((void *)0)) - st.st_mtim.tv_sec > 300) {
      unlink(log->path);
      continue;
    }
    sleep(2);
  }
  close(fd);
  if (stat(log->path, &st) == 0)
    log->lock = st.st_mtim.tv_sec;
  return 0;
}

abbrev «log_lock» := sourceTU_fn_log_lock

#[unproved]
c_fn static void log_touch(struct log * log) {
  struct stat st;
  strcpy(log->end, ".lock");
  utimes(log->path, ((void *)0));
  if (stat(log->path, &st) == 0)
    log->lock = st.st_mtim.tv_sec;
}

abbrev «log_touch» := sourceTU_fn_log_touch

#[unproved]
c_fn static int log_check(struct log * log) {
  struct stat st;
  strcpy(log->end, ".lock");
  if (stat(log->path, &st) || st.st_mtim.tv_sec != log->lock)
    return 1;
  log_touch(log);
  return 0;
}

abbrev «log_check» := sourceTU_fn_log_check

#[unproved]
c_fn static void log_unlock(struct log * log) {
  if (log_check(log))
    return;
  strcpy(log->end, ".lock");
  unlink(log->path);
  log->lock = 0;
}

abbrev «log_unlock» := sourceTU_fn_log_unlock

#[unproved]
c_fn static int log_head(struct log * log) {
  int op;
  unsigned char buf[51];
  if (lseek(log->fd, 0, 0) < 0 || read(log->fd, buf, (sizeof((log_gzhead))) + (sizeof((log_gzext)))) != (sizeof((log_gzhead))) + (sizeof((log_gzext))) || memcmp(buf, log_gzhead, (sizeof((log_gzhead))))) {
    return -1;
  }
  log->first = ((((buf + (sizeof((log_gzhead))))[0] + ((uint)((buf + (sizeof((log_gzhead))))[1]) << 8)) + ((ulong)((buf + (sizeof((log_gzhead))) + 2)[0] + ((uint)((buf + (sizeof((log_gzhead))) + 2)[1]) << 8)) << 16)) + ((off_t)(((buf + (sizeof((log_gzhead))) + 4)[0] + ((uint)((buf + (sizeof((log_gzhead))) + 4)[1]) << 8)) + ((ulong)((buf + (sizeof((log_gzhead))) + 4 + 2)[0] + ((uint)((buf + (sizeof((log_gzhead))) + 4 + 2)[1]) << 8)) << 16)) << 32));
  log->last = ((((buf + (sizeof((log_gzhead))) + 8)[0] + ((uint)((buf + (sizeof((log_gzhead))) + 8)[1]) << 8)) + ((ulong)((buf + (sizeof((log_gzhead))) + 8 + 2)[0] + ((uint)((buf + (sizeof((log_gzhead))) + 8 + 2)[1]) << 8)) << 16)) + ((off_t)(((buf + (sizeof((log_gzhead))) + 8 + 4)[0] + ((uint)((buf + (sizeof((log_gzhead))) + 8 + 4)[1]) << 8)) + ((ulong)((buf + (sizeof((log_gzhead))) + 8 + 4 + 2)[0] + ((uint)((buf + (sizeof((log_gzhead))) + 8 + 4 + 2)[1]) << 8)) << 16)) << 32));
  log->ccrc = (((buf + (sizeof((log_gzhead))) + 16)[0] + ((uint)((buf + (sizeof((log_gzhead))) + 16)[1]) << 8)) + ((ulong)((buf + (sizeof((log_gzhead))) + 16 + 2)[0] + ((uint)((buf + (sizeof((log_gzhead))) + 16 + 2)[1]) << 8)) << 16));
  log->clen = (((buf + (sizeof((log_gzhead))) + 20)[0] + ((uint)((buf + (sizeof((log_gzhead))) + 20)[1]) << 8)) + ((ulong)((buf + (sizeof((log_gzhead))) + 20 + 2)[0] + ((uint)((buf + (sizeof((log_gzhead))) + 20 + 2)[1]) << 8)) << 16));
  log->tcrc = (((buf + (sizeof((log_gzhead))) + 24)[0] + ((uint)((buf + (sizeof((log_gzhead))) + 24)[1]) << 8)) + ((ulong)((buf + (sizeof((log_gzhead))) + 24 + 2)[0] + ((uint)((buf + (sizeof((log_gzhead))) + 24 + 2)[1]) << 8)) << 16));
  log->tlen = (((buf + (sizeof((log_gzhead))) + 28)[0] + ((uint)((buf + (sizeof((log_gzhead))) + 28)[1]) << 8)) + ((ulong)((buf + (sizeof((log_gzhead))) + 28 + 2)[0] + ((uint)((buf + (sizeof((log_gzhead))) + 28 + 2)[1]) << 8)) << 16));
  log->stored = ((buf + (sizeof((log_gzhead))) + 32)[0] + ((uint)((buf + (sizeof((log_gzhead))) + 32)[1]) << 8));
  log->back = 3 + (buf[(sizeof((log_gzhead))) + 34] & 7);
  op = (buf[(sizeof((log_gzhead))) + 34] >> 3) & 3;
  return op;
}

abbrev «log_head» := sourceTU_fn_log_head

#[unproved]
c_fn static int log_mark(struct log * log, int op) {
  int ret;
  unsigned char ext[35];
  do {
    do {
      do {
        (ext)[0] = log->first;
        (ext)[1] = (log->first) >> 8;
      } while (0);
      do {
        (ext + 2)[0] = log->first >> 16;
        (ext + 2)[1] = (log->first >> 16) >> 8;
      } while (0);
    } while (0);
    do {
      do {
        (ext + 4)[0] = log->first >> 32;
        (ext + 4)[1] = (log->first >> 32) >> 8;
      } while (0);
      do {
        (ext + 4 + 2)[0] = log->first >> 32 >> 16;
        (ext + 4 + 2)[1] = (log->first >> 32 >> 16) >> 8;
      } while (0);
    } while (0);
  } while (0);
  do {
    do {
      do {
        (ext + 8)[0] = log->last;
        (ext + 8)[1] = (log->last) >> 8;
      } while (0);
      do {
        (ext + 8 + 2)[0] = log->last >> 16;
        (ext + 8 + 2)[1] = (log->last >> 16) >> 8;
      } while (0);
    } while (0);
    do {
      do {
        (ext + 8 + 4)[0] = log->last >> 32;
        (ext + 8 + 4)[1] = (log->last >> 32) >> 8;
      } while (0);
      do {
        (ext + 8 + 4 + 2)[0] = log->last >> 32 >> 16;
        (ext + 8 + 4 + 2)[1] = (log->last >> 32 >> 16) >> 8;
      } while (0);
    } while (0);
  } while (0);
  do {
    do {
      (ext + 16)[0] = log->ccrc;
      (ext + 16)[1] = (log->ccrc) >> 8;
    } while (0);
    do {
      (ext + 16 + 2)[0] = log->ccrc >> 16;
      (ext + 16 + 2)[1] = (log->ccrc >> 16) >> 8;
    } while (0);
  } while (0);
  do {
    do {
      (ext + 20)[0] = log->clen;
      (ext + 20)[1] = (log->clen) >> 8;
    } while (0);
    do {
      (ext + 20 + 2)[0] = log->clen >> 16;
      (ext + 20 + 2)[1] = (log->clen >> 16) >> 8;
    } while (0);
  } while (0);
  do {
    do {
      (ext + 24)[0] = log->tcrc;
      (ext + 24)[1] = (log->tcrc) >> 8;
    } while (0);
    do {
      (ext + 24 + 2)[0] = log->tcrc >> 16;
      (ext + 24 + 2)[1] = (log->tcrc >> 16) >> 8;
    } while (0);
  } while (0);
  do {
    do {
      (ext + 28)[0] = log->tlen;
      (ext + 28)[1] = (log->tlen) >> 8;
    } while (0);
    do {
      (ext + 28 + 2)[0] = log->tlen >> 16;
      (ext + 28 + 2)[1] = (log->tlen >> 16) >> 8;
    } while (0);
  } while (0);
  do {
    (ext + 32)[0] = log->stored;
    (ext + 32)[1] = (log->stored) >> 8;
  } while (0);
  ext[34] = log->back - 3 + (op << 3);
  fsync(log->fd);
  ret = lseek(log->fd, (sizeof((log_gzhead))), 0) < 0 || write(log->fd, ext, (sizeof((log_gzext)))) != (sizeof((log_gzext))) ? -1 : 0;
  fsync(log->fd);
  return ret;
}

abbrev «log_mark» := sourceTU_fn_log_mark

#[unproved]
c_fn static int log_last(struct log * log, int last) {
  int back;
  int len;
  int mask;
  unsigned char buf[6];
  back = log->last == log->first ? log->back : 8;
  len = back > 8 ? 2 : 1;
  mask = 128 >> ((back - 1) & 7);
  buf[0] = 0;
  if (back != 8 && (lseek(log->fd, log->last - len, 0) < 0 || read(log->fd, buf, 1) != 1))
    return -1;
  buf[1] = 0;
  buf[2 - len] = (*buf & (mask - 1)) + (last ? mask : 0);
  do {
    (buf + 2)[0] = log->stored;
    (buf + 2)[1] = (log->stored) >> 8;
  } while (0);
  do {
    (buf + 4)[0] = log->stored ^ 65535;
    (buf + 4)[1] = (log->stored ^ 65535) >> 8;
  } while (0);
  return lseek(log->fd, log->last - len, 0) < 0 || write(log->fd, buf + 2 - len, len + 4) != len + 4 || lseek(log->fd, log->stored, 1) < 0 ? -1 : 0;
}

abbrev «log_last» := sourceTU_fn_log_last

#[unproved]
c_fn static int log_append(struct log * log, unsigned char * data, size_t len) {
  uint put;
  off_t end;
  unsigned char buf[8];
  if (log_last(log, 1))
    return -1;
  while (len) {
    put = (16 << 10) - log->stored;
    if (put > len)
      put = (uint)len;
    if (put) {
      if (write(log->fd, data, put) != put)
        return -1;
      ;
      log->tcrc = crc32(log->tcrc, data, put);
      log->tlen += put;
      log->stored += put;
      data += put;
      len -= put;
    }
    if (len) {
      if (log_last(log, 0))
        return -1;
      log->last += 4 + log->stored + 1;
      log->stored = 0;
    }
    if (log_last(log, 1))
      return -1;
    ;
  }
  do {
    do {
      (buf)[0] = log->tcrc;
      (buf)[1] = (log->tcrc) >> 8;
    } while (0);
    do {
      (buf + 2)[0] = log->tcrc >> 16;
      (buf + 2)[1] = (log->tcrc >> 16) >> 8;
    } while (0);
  } while (0);
  do {
    do {
      (buf + 4)[0] = log->tlen;
      (buf + 4)[1] = (log->tlen) >> 8;
    } while (0);
    do {
      (buf + 4 + 2)[0] = log->tlen >> 16;
      (buf + 4 + 2)[1] = (log->tlen >> 16) >> 8;
    } while (0);
  } while (0);
  if (write(log->fd, buf, 8) != 8 || (end = lseek(log->fd, 0, 1)) < 0 || ftruncate(log->fd, end))
    return -1;
  if (log_mark(log, 0))
    return -1;
  strcpy(log->end, ".add");
  unlink(log->path);
  return 0;
}

abbrev «log_append» := sourceTU_fn_log_append

#[unproved]
c_fn static int log_replace(struct log * log) {
  int ret;
  char * dest;
  strcpy(log->end, ".add");
  unlink(log->path);
  ;
  strcpy(log->end, ".dict");
  dest = malloc(strlen(log->path) + 1);
  if (dest == ((void *)0))
    return -2;
  strcpy(dest, log->path);
  strcpy(log->end, ".temp");
  ret = rename(log->path, dest);
  free(dest);
  if (ret && (*__errno_location()) != 2)
    return -1;
  ;
  return log_mark(log, 0);
}

abbrev «log_replace» := sourceTU_fn_log_replace

#[unproved]
c_fn static int log_compress(struct log * log, unsigned char * data, size_t len) {
  int fd;
  uint got;
  uint max;
  ssize_t dict;
  off_t end;
  z_stream strm;
  unsigned char buf[32768];
  if (len) {
    strm.zalloc = 0;
    strm.zfree = 0;
    strm.opaque = 0;
    if (deflateInit2_((&strm), ((-1)), (8), (-15), (8), (0), "1.4.0.1-motley", (int)(sizeof(z_stream))) != 0)
      return -2;
    strcpy(log->end, ".dict");
    fd = open(log->path, 0, 0);
    if (fd >= 0) {
      dict = read(fd, buf, 32768U);
      close(fd);
      if (dict < 0) {
        deflateEnd(&strm);
        return -1;
      }
      if (dict)
        deflateSetDictionary(&strm, buf, (uint)dict);
    }
    log_touch(log);
    if (lseek(log->fd, log->first - (log->back > 8 ? 2 : 1), 0) < 0 || read(log->fd, buf, 1) != 1 || lseek(log->fd, -1, 1) < 0) {
      deflateEnd(&strm);
      return -1;
    }
    deflatePrime(&strm, (8 - log->back) & 7, *buf);
    strm.next_in = data;
    max = (((uint)0 - 1) >> 1) + 1;
    do {
      strm.avail_in = len > max ? max : (uint)len;
      len -= strm.avail_in;
      do {
        strm.avail_out = 32768U;
        strm.next_out = buf;
        deflate(&strm, len ? 0 : 1);
        got = 32768U - strm.avail_out;
        if (got && write(log->fd, buf, got) != got) {
          deflateEnd(&strm);
          return -1;
        }
        log_touch(log);
      } while (strm.avail_out == 0);
    } while (len);
    deflateEnd(&strm);
    ;
    if ((log->first = lseek(log->fd, -1, 1)) < 0 || read(log->fd, buf, 1) != 1)
      return -1;
    log->first++;
    if (*buf) {
      log->back = 1;
      while ((*buf & ((uint)1 << (8 - log->back++))) == 0)
        ;
    } else
      log->back = 10;
    log->ccrc = log->tcrc;
    log->clen = log->tlen;
  } else {
    log->tcrc = log->ccrc;
    log->tlen = log->clen;
  }
  log->last = log->first;
  log->stored = 0;
  do {
    do {
      (buf)[0] = log->tcrc;
      (buf)[1] = (log->tcrc) >> 8;
    } while (0);
    do {
      (buf + 2)[0] = log->tcrc >> 16;
      (buf + 2)[1] = (log->tcrc >> 16) >> 8;
    } while (0);
  } while (0);
  do {
    do {
      (buf + 4)[0] = log->tlen;
      (buf + 4)[1] = (log->tlen) >> 8;
    } while (0);
    do {
      (buf + 4 + 2)[0] = log->tlen >> 16;
      (buf + 4 + 2)[1] = (log->tlen >> 16) >> 8;
    } while (0);
  } while (0);
  if (log_last(log, 1) || write(log->fd, buf, 8) != 8 || (end = lseek(log->fd, 0, 1)) < 0 || ftruncate(log->fd, end))
    return -1;
  ;
  if (log_mark(log, 3))
    return -1;
  return log_replace(log);
}

abbrev «log_compress» := sourceTU_fn_log_compress

#[unproved]
c_fn static void log_log(struct log * log, int op, char * record) {
  time_t now;
  FILE * rec;
  now = time(((void *)0));
  strcpy(log->end, ".repairs");
  rec = fopen(log->path, "a");
  if (rec == ((void *)0))
    return;
  fprintf(rec, "%.24s %s recovery: %s\x0a", ctime(&now), op == 1 ? "append" : (op == 2 ? "compress" : "replace"), record);
  fclose(rec);
  return;
}

abbrev «log_log» := sourceTU_fn_log_log

#[unproved]
c_fn static int log_recover(struct log * log, int op) {
  int fd;
  int ret = 0;
  unsigned char * data = ((void *)0);
  size_t len = 0;
  struct stat st;
  log_log(log, op, "start");
  if (op == 1 || op == 2) {
    strcpy(log->end, ".add");
    if (stat(log->path, &st) == 0 && st.st_size) {
      len = (size_t)(st.st_size);
      if ((off_t)len != st.st_size || (data = malloc(st.st_size)) == ((void *)0)) {
        log_log(log, op, "allocation failure");
        return -2;
      }
      if ((fd = open(log->path, 0, 0)) < 0) {
        free(data);
        log_log(log, op, ".add file read failure");
        return -1;
      }
      ret = (size_t)read(fd, data, len) != len;
      close(fd);
      if (ret) {
        free(data);
        log_log(log, op, ".add file read failure");
        return -1;
      }
      log_log(log, op, "loaded .add file");
    } else
      log_log(log, op, "missing .add file!");
  }
  switch (op) {
  case 1:
    ret = log_append(log, data, len);
  break;
  case 2:
    ret = log_compress(log, data, len);
  break;
  case 3:
    ret = log_replace(log);
  }
  log_log(log, op, ret ? "failure" : "complete");
  if (data != ((void *)0))
    free(data);
  return ret;
}

abbrev «log_recover» := sourceTU_fn_log_recover

#[unproved]
c_fn static void log_close(struct log * log) {
  if (log->fd >= 0)
    close(log->fd);
  log->fd = -1;
  log_unlock(log);
}

abbrev «log_close» := sourceTU_fn_log_close

#[unproved]
c_fn static int log_open(struct log * log) {
  int op;
  if (log->fd >= 0)
    close(log->fd);
  log->fd = -1;
  if (log_lock(log) < 0)
    return -1;
  strcpy(log->end, ".gz");
  log->fd = open(log->path, 2 | 64, 420);
  if (log->fd < 0) {
    log_close(log);
    return -1;
  }
  if (lseek(log->fd, 0, 2) == 0) {
    if (write(log->fd, log_gzhead, (sizeof((log_gzhead)))) != (sizeof((log_gzhead))) || write(log->fd, log_gzext, (sizeof((log_gzext)))) != (sizeof((log_gzext))) || write(log->fd, log_gzbody, (sizeof((log_gzbody)))) != (sizeof((log_gzbody)))) {
      log_close(log);
      return -1;
    }
    strcpy(log->end, ".dict");
    unlink(log->path);
  }
  if ((op = log_head(log)) < 0) {
    log_close(log);
    return -1;
  }
  if (op != 0 && log_recover(log, op)) {
    log_close(log);
    return -1;
  }
  log_touch(log);
  return 0;
}

abbrev «log_open» := sourceTU_fn_log_open

#[unproved]
c_fn gzlog * gzlog_open(char * path) {
  size_t n;
  struct log * log;
  if (path == ((void *)0) || *path == 0)
    return ((void *)0);
  log = malloc((sizeof(struct log)));
  if (log == ((void *)0))
    return ((void *)0);
  strcpy(log->id, "F\x1dz");
  log->fd = -1;
  n = strlen(path);
  log->path = malloc(n + 9);
  if (log->path == ((void *)0)) {
    free(log);
    return ((void *)0);
  }
  strcpy(log->path, path);
  log->end = log->path + n;
  if (log_open(log)) {
    free(log->path);
    free(log);
    return ((void *)0);
  }
  return log;
}

abbrev «gzlog_open» := sourceTU_fn_gzlog_open

#[unproved]
c_fn int gzlog_compress(gzlog * logd) {
  int fd;
  int ret;
  uint block;
  size_t len;
  size_t next;
  unsigned char * data;
  unsigned char buf[5];
  struct log * log = logd;
  if (log == ((void *)0) || strcmp(log->id, "F\x1dz"))
    return -3;
  if (log_check(log) && log_open(log))
    return -1;
  len = ((size_t)(log->last - log->first) & ~(((size_t)1 << 10) - 1)) + log->stored;
  if ((data = malloc(len)) == ((void *)0))
    return -2;
  do {
    if (lseek(log->fd, log->first - 1, 0) < 0)
      break;
    next = 0;
    while (next < len) {
      if (read(log->fd, buf, 5) != 5)
        break;
      block = ((buf + 1)[0] + ((uint)((buf + 1)[1]) << 8));
      if (next + block > len || read(log->fd, (char *)data + next, block) != block)
        break;
      next += block;
    }
    if (lseek(log->fd, 0, 1) != log->last + 4 + log->stored)
      break;
    log_touch(log);
    strcpy(log->end, ".add");
    fd = open(log->path, 1 | 64 | 512, 420);
    if (fd < 0)
      break;
    ret = (size_t)write(fd, data, len) != len;
    if (ret | close(fd))
      break;
    log_touch(log);
    strcpy(log->end, ".temp");
    fd = open(log->path, 1 | 64 | 512, 420);
    if (fd < 0)
      break;
    next = 32768U > len ? len : 32768U;
    ret = (size_t)write(fd, (char *)data + len - next, next) != next;
    if (ret | close(fd))
      break;
    log_touch(log);
    log->last = log->first;
    log->stored = 0;
    if (log_mark(log, 2))
      break;
    ;
    ret = log_compress(log, data, len);
    free(data);
    return ret;
  } while (0);
  free(data);
  return -1;
}

abbrev «gzlog_compress» := sourceTU_fn_gzlog_compress

#[unproved]
c_fn int gzlog_write(gzlog * logd, void * data, size_t len) {
  int fd;
  int ret;
  struct log * log = logd;
  if (log == ((void *)0) || strcmp(log->id, "F\x1dz"))
    return -3;
  if (data == ((void *)0) || len <= 0)
    return 0;
  if (log_check(log) && log_open(log))
    return -1;
  strcpy(log->end, ".add");
  fd = open(log->path, 1 | 64 | 512, 420);
  if (fd < 0)
    return -1;
  ret = (size_t)write(fd, data, len) != len;
  if (ret | close(fd))
    return -1;
  log_touch(log);
  if (log_mark(log, 1))
    return -1;
  ;
  if (log_append(log, data, len))
    return -1;
  if (((log->last - log->first) >> 10) + (log->stored >> 10) < 1024)
    return 0;
  return gzlog_compress(log);
}

abbrev «gzlog_write» := sourceTU_fn_gzlog_write

#[unproved]
c_fn int gzlog_close(gzlog * logd) {
  struct log * log = logd;
  if (log == ((void *)0) || strcmp(log->id, "F\x1dz"))
    return -3;
  log_close(log);
  if (log->path != ((void *)0))
    free(log->path);
  strcpy(log->id, "bad");
  free(log);
  return 0;
}

abbrev «gzlog_close» := sourceTU_fn_gzlog_close

c_tu_end sourceTU

end Zlib.Code.examples.Gzlog
