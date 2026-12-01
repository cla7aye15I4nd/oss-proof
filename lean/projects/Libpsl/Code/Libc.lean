import C99.DSL

/-! Declarations used by libpsl at the x86-64 glibc boundary. Streams are opaque.
The native compiler reads its own headers. The ABI check compares the concrete
status and time layouts used by the C body with those headers. -/

namespace Libpsl.Psl

open C99 Machine

c_header_begin libcABI "libpsl-target-abi.h"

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

c_typedef __ssize_t ssize_t;

c_typedef __time_t time_t;

c_typedef unsigned long size_t;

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

c_proto extern int stat(const char * __file, struct stat * __buf);

c_fwd struct _IO_FILE;

c_typedef struct _IO_FILE FILE;

c_proto extern int fclose(FILE * __stream);

c_proto extern FILE * fopen(const char * __filename, const char * __modes);

c_proto extern char * fgets(char * __s, int __n, FILE * __stream);

c_proto extern unsigned long fread(void * __ptr, size_t __size, size_t __n, FILE * __stream);

c_proto extern int feof(FILE * __stream);

c_proto extern int atoi(const char * __nptr);

c_proto extern void * malloc(size_t __size);

c_proto extern void * calloc(size_t __nmemb, size_t __size);

c_proto extern void * realloc(void * __ptr, size_t __size);

c_proto extern void free(void * __ptr);

c_typedef int (*__compar_fn_t)(const void *, const void *);

c_proto extern void qsort(void * __base, size_t __nmemb, size_t __size, __compar_fn_t __compar);

c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_proto extern void * memchr(const void * __s, int __c, size_t __n);

c_proto extern char * strcpy(char * __dest, const char * __src);

c_proto extern int strcmp(const char * __s1, const char * __s2);

c_proto extern int strncmp(const char * __s1, const char * __s2, size_t __n);

c_proto extern char * strchr(const char * __s, int __c);

c_proto extern char * strstr(const char * __haystack, const char * __needle);

c_proto extern unsigned long strlen(const char * __s);

c_header_end libcABI

end Libpsl.Psl
