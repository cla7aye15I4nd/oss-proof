import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Crypto.ODir

open C99

c_tu_begin sourceTU "crypto/o_dir.c"


c_typedef unsigned long __ino_t;

c_typedef long __off_t;

c_typedef unsigned long size_t;

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_proto size_t OPENSSL_strlcpy(char * dst, const char * src, size_t siz);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_fwd struct OPENSSL_dir_context_st;

c_typedef struct OPENSSL_dir_context_st OPENSSL_DIR_CTX;

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_struct dirent {
  __ino_t d_ino;
  __off_t d_off;
  unsigned short d_reclen;
  unsigned char d_type;
  char d_name[256];
};

c_fwd struct __dirstream;

c_typedef struct __dirstream DIR;

c_pp "extern int closedir(DIR *) __attribute__((nonnull(1)));"
c_proto extern int closedir(DIR * __dirp);

c_pp "extern DIR * opendir(const char *) __attribute__((nonnull(1), malloc));"
c_proto extern DIR * opendir(const char * __name);

c_pp "extern struct dirent * readdir(DIR *) __attribute__((nonnull(1)));"
c_proto extern struct dirent * readdir(DIR * __dirp);

c_struct OPENSSL_dir_context_st {
  DIR * dir;
  char entry_name[4097];
};

c_fn const char * OPENSSL_DIR_read(OPENSSL_DIR_CTX * * ctx, const char * directory) {
  struct dirent * direntry = ((void *)0);
  if (ctx == ((void *)0) || directory == ((void *)0)) {
    (*__errno_location()) = 22;
    return 0;
  }
  (*__errno_location()) = 0;
  if (*ctx == ((void *)0)) {
    *ctx = malloc((sizeof((**ctx))));
    if (*ctx == ((void *)0)) {
      (*__errno_location()) = 12;
      return 0;
    }
    memset(*ctx, 0, (sizeof((**ctx))));
    (*ctx)->dir = opendir(directory);
    if ((*ctx)->dir == ((void *)0)) {
      int save_errno = (*__errno_location());
      free(*ctx);
      *ctx = ((void *)0);
      (*__errno_location()) = save_errno;
      return 0;
    }
  }
  direntry = readdir((*ctx)->dir);
  if (direntry == ((void *)0)) {
    return 0;
  }
  OPENSSL_strlcpy((*ctx)->entry_name, direntry->d_name, (sizeof(((*ctx)->entry_name))));
  return (*ctx)->entry_name;
}

c_fn int OPENSSL_DIR_end(OPENSSL_DIR_CTX * * ctx) {
  if (ctx != ((void *)0) && *ctx != ((void *)0)) {
    int ret = closedir((*ctx)->dir);
    free(*ctx);
    switch (ret) {
    case 0:
      return 1;
    case -1:
      return 0;
    default:
      break;
    }
  }
  (*__errno_location()) = 22;
  return 0;
}

c_tu_end sourceTU

end OpenSSL.Crypto.ODir
