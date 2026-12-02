import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Liblutil.Passfile

open C99

c_tu_begin sourceTU "libraries/liblutil/passfile.c"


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

c_typedef long __syscall_slong_t;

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

c_pp "extern int fclose(FILE *) __attribute__((nonnull(1)));"
c_proto extern int fclose(FILE * __stream);

c_pp "extern FILE * fopen(const char *restrict, const char *restrict) __attribute__((malloc));"
c_proto extern FILE * fopen(const char * __filename, const char * __modes);

c_pp "extern int fprintf(FILE *restrict, const char *restrict, ...) __attribute__((nonnull(1)));"
c_proto extern int fprintf(FILE * __stream, const char * __format, ...);

c_pp "extern unsigned long fread(void *restrict, size_t, size_t, FILE *restrict) __attribute__((nonnull(4)));"
c_proto extern unsigned long fread(void * __ptr, size_t __size, size_t __n, FILE * __stream);

c_pp "extern int feof(FILE *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int feof(FILE * __stream);

c_pp "extern int ferror(FILE *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int ferror(FILE * __stream);

c_pp "extern void perror(const char *) __attribute__((cold));"
c_proto extern void perror(const char * __s);

c_pp "extern int fileno(FILE *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int fileno(FILE * __stream);

c_struct timespec {
  __time_t tv_sec;
  __syscall_slong_t tv_nsec;
};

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

c_pp "extern int fstat(int, struct stat *) __attribute__((nothrow, nonnull(2)));"
c_proto extern int fstat(int __fd, struct stat * __buf);

c_typedef unsigned long ber_len_t;

c_struct berval {
  ber_len_t bv_len;
  char * bv_val;
};

c_proto extern void * ber_memalloc(ber_len_t s);

c_proto extern void * ber_memrealloc(void * p, ber_len_t s);

c_proto extern void ber_memfree(void * p);

c_proto extern int lutil_get_filed_password(const char * filename, struct berval * arg1);

c_fn int lutil_get_filed_password(const char * filename, struct berval * passwd) {
  size_t nread;
  size_t nleft;
  size_t nr;
  FILE * f = fopen(filename, "r");
  if (f == ((void *)0)) {
    perror(filename);
    return -1;
  }
  passwd->bv_val = ((void *)0);
  passwd->bv_len = 4096;
  {
    struct stat sb;
    if (fstat(fileno(f), &sb) == 0) {
      if (sb.st_mode & 6) {
        fprintf(stderr, "Warning: Password file %s is publicly readable/writeable\x0a", filename);
      }
      if (sb.st_size)
        passwd->bv_len = sb.st_size;
    }
  }
  passwd->bv_val = (char *)ber_memalloc(passwd->bv_len + 1);
  if (passwd->bv_val == ((void *)0)) {
    perror(filename);
    fclose(f);
    return -1;
  }
  nread = 0;
  nleft = passwd->bv_len;
  do {
    if (nleft == 0) {
      char * p = (char *)ber_memrealloc(passwd->bv_val, 2 * passwd->bv_len + 1);
      if (p == ((void *)0)) {
        ber_memfree(passwd->bv_val);
        passwd->bv_val = ((void *)0);
        passwd->bv_len = 0;
        fclose(f);
        return -1;
      }
      nleft = passwd->bv_len;
      passwd->bv_len *= 2;
      passwd->bv_val = p;
    }
    nr = fread(&passwd->bv_val[nread], 1, nleft, f);
    if (nr < nleft && ferror(f)) {
      ber_memfree(passwd->bv_val);
      passwd->bv_val = ((void *)0);
      passwd->bv_len = 0;
      fclose(f);
      return -1;
    }
    nread += nr;
    nleft -= nr;
  } while (!feof(f));
  passwd->bv_len = nread;
  passwd->bv_val[nread] = '\x00';
  fclose(f);
  return 0;
}

c_tu_end sourceTU

end OpenLDAP.Liblutil.Passfile
