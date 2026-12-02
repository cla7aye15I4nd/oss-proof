import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoRand.Randfile

open C99

c_tu_begin sourceTU "crypto/rand/randfile.c"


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

c_typedef long __syscall_slong_t;

c_typedef unsigned long size_t;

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

c_pp "extern int fclose(FILE *) __attribute__((nonnull(1)));"
c_proto extern int fclose(FILE * __stream);

c_pp "extern FILE * fdopen(int, const char *) __attribute__((nothrow, malloc));"
c_proto extern FILE * fdopen(int __fd, const char * __modes);

c_pp "extern void setbuf(FILE *restrict, char *restrict) __attribute__((nothrow, nonnull(1)));"
c_proto extern void setbuf(FILE * __stream, char * __buf);

c_pp "extern unsigned long fread(void *restrict, size_t, size_t, FILE *restrict) __attribute__((nonnull(4)));"
c_proto extern unsigned long fread(void * __ptr, size_t __size, size_t __n, FILE * __stream);

c_pp "extern unsigned long fwrite(const void *restrict, size_t, size_t, FILE *restrict) __attribute__((nonnull(4)));"
c_proto extern unsigned long fwrite(const void * __ptr, size_t __size, size_t __n, FILE * __s);

c_pp "extern void clearerr(FILE *) __attribute__((nothrow, nonnull(1)));"
c_proto extern void clearerr(FILE * __stream);

c_pp "extern int ferror(FILE *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int ferror(FILE * __stream);

c_pp "extern int fileno(FILE *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int fileno(FILE * __stream);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_proto extern int close(int __fd);

c_pp "extern char * strcpy(char *restrict, const char *restrict) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern char * strcpy(char * __dest, const char * __src);

c_pp "extern char * strcat(char *restrict, const char *restrict) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern char * strcat(char * __dest, const char * __src);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto char * ossl_safe_getenv(const char * name);

c_proto FILE * openssl_fopen(const char * filename, const char * mode);

c_proto int RAND_priv_bytes(unsigned char * buf, int num);

c_proto void RAND_add(const void * buf, int num, double randomness);

c_proto int RAND_status(void);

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

c_pp "extern int stat(const char *restrict, struct stat *restrict) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern int stat(const char * __file, struct stat * __buf);

c_pp "extern int fstat(int, struct stat *) __attribute__((nothrow, nonnull(2)));"
c_proto extern int fstat(int __fd, struct stat * __buf);

c_pp "extern int chmod(const char *, __mode_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern int chmod(const char * __file, __mode_t __mode);

c_pp "extern int open(const char *, int, ...) __attribute__((nonnull(1)));"
c_proto extern int open(const char * __file, int __oflag, ...);

c_fn int RAND_load_file(const char * file, long bytes) {
  unsigned char buf[1280];
  struct stat sb;
  int i;
  int n;
  int ret = 0;
  FILE * in;
  if (bytes == 0)
    return 0;
  if ((in = openssl_fopen(file, "rb")) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/rand/randfile.c", 106, __func__), ERR_set_error)(36, 121, "Filename=%s", file);
    return -1;
  }
  if (fstat(fileno(in), &sb) < 0) {
    (ERR_new(), ERR_set_debug("crypto/rand/randfile.c", 113, __func__), ERR_set_error)(36, 113, "Filename=%s", file);
    fclose(in);
    return -1;
  }
  if (bytes < 0) {
    if ((((sb.st_mode)) & 61440) == (32768))
      bytes = sb.st_size;
    else
      bytes = 256;
  }
  setbuf(in, ((void *)0));
  for (; ; ) {
    if (bytes > 0)
      n = (bytes <= (1024 + 256)) ? (int)bytes : 1024;
    else
      n = (1024 + 256);
    i = (int)fread(buf, 1, n, in);
    if (ferror(in) && (*__errno_location()) == 4) {
      clearerr(in);
      if (i == 0)
        continue;
    }
    if (i == 0)
      break;
    RAND_add(buf, i, (double)i);
    ret += i;
    if (bytes > 0 && (bytes -= i) <= 0)
      break;
    if (ret > 2147483647 - (1024 + 256))
      break;
  }
  OPENSSL_cleanse(buf, (sizeof((buf))));
  fclose(in);
  if (!RAND_status()) {
    (ERR_new(), ERR_set_debug("crypto/rand/randfile.c", 178, __func__), ERR_set_error)(36, 118, "Filename=%s", file);
    return -1;
  }
  return ret;
}

c_fn int RAND_write_file(const char * file) {
  unsigned char buf[1024];
  int ret = -1;
  FILE * out = ((void *)0);
  struct stat sb;
  if (stat(file, &sb) >= 0 && !((((sb.st_mode)) & 61440) == (32768))) {
    (ERR_new(), ERR_set_debug("crypto/rand/randfile.c", 194, __func__), ERR_set_error)(36, 122, "Filename=%s", file);
    return -1;
  }
  if (RAND_priv_bytes(buf, (int)(sizeof((buf)))) != 1)
    return -1;
  {
    int fd = open(file, 1 | 64 | 0, 384);
    if (fd != -1) {
      out = fdopen(fd, "wb");
      if (out == ((void *)0)) {
        close(fd);
        (ERR_new(), ERR_set_debug("crypto/rand/randfile.c", 219, __func__), ERR_set_error)(36, 121, "Filename=%s", file);
        return -1;
      }
    }
  }
  if (out == ((void *)0))
    out = openssl_fopen(file, "wb");
  if (out == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/rand/randfile.c", 251, __func__), ERR_set_error)(36, 121, "Filename=%s", file);
    return -1;
  }
  chmod(file, 384);
  ret = (int)fwrite(buf, 1, 1024, out);
  fclose(out);
  OPENSSL_cleanse(buf, 1024);
  return ret;
}

c_fn const char * RAND_file_name(char * buf, size_t size) {
  char * s = ((void *)0);
  size_t len;
  int use_randfile = 1;
  if ((s = ossl_safe_getenv("RANDFILE")) == ((void *)0) || *s == '\x00') {
    use_randfile = 0;
    s = ossl_safe_getenv("HOME");
  }
  if (s == ((void *)0) || *s == '\x00')
    return ((void *)0);
  len = strlen(s);
  if (use_randfile) {
    if (len + 1 >= size)
      return ((void *)0);
    strcpy(buf, s);
  } else {
    if (len + 1 + strlen(".rnd") + 1 >= size)
      return ((void *)0);
    strcpy(buf, s);
    strcat(buf, "/");
    strcat(buf, ".rnd");
  }
  return buf;
}

c_tu_end sourceTU

end OpenSSL.CryptoRand.Randfile
