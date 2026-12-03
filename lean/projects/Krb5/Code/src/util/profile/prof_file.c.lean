import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.UtilProfile.ProfFile

open C99

c_tu_begin sourceTU "src/util/profile/prof_file.c"


c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_proto extern _Bool __assert_single_arg(_Bool arg0);

c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern char * strdup(const char *) __attribute__((nothrow, malloc, nonnull(1)));"
c_proto extern char * strdup(const char * __s);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_pp "extern char * strerror(int) __attribute__((nothrow));"
c_proto extern char * strerror(int __errnum);

c_pp "extern size_t strlcpy(char *restrict, const char *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern size_t strlcpy(char * __dest, const char * __src, size_t __n);

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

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

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef __uid_t uid_t;

c_typedef __time_t time_t;

c_fn static inline __uint16_t __bswap_16(__uint16_t __bsx) {
  return ((__uint16_t)((((__bsx) >> 8) & 255) | (((__bsx) & 255) << 8)));
}

c_fn static inline __uint32_t __bswap_32(__uint32_t __bsx) {
  return ((((__bsx) & 4278190080U) >> 24) | (((__bsx) & 16711680U) >> 8) | (((__bsx) & 65280U) << 8) | (((__bsx) & 255U) << 24));
}

c_fn static inline __uint64_t __bswap_64(__uint64_t __bsx) {
  return ((((__bsx) & 18374686479671623680ULL) >> 56) | (((__bsx) & 71776119061217280ULL) >> 40) | (((__bsx) & 280375465082880ULL) >> 24) | (((__bsx) & 1095216660480ULL) >> 8) | (((__bsx) & 4278190080ULL) << 8) | (((__bsx) & 16711680ULL) << 24) | (((__bsx) & 65280ULL) << 40) | (((__bsx) & 255ULL) << 56));
}

c_struct timespec {
  __time_t tv_sec;
  __syscall_slong_t tv_nsec;
};

c_struct __pthread_internal_list {
  struct __pthread_internal_list * __prev;
  struct __pthread_internal_list * __next;
};

c_typedef struct __pthread_internal_list __pthread_list_t;

c_struct __pthread_mutex_s {
  int __lock;
  unsigned int __count;
  int __owner;
  unsigned int __nusers;
  int __kind;
  short __spins;
  short __unused;
  __pthread_list_t __list;
};

c_typedef int pthread_once_t;

c_typedef union {
  struct __pthread_mutex_s __data;
  char __size[40];
  long __align;
} pthread_mutex_t;

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void * calloc(size_t, size_t) __attribute__((nothrow, malloc));"
c_proto extern void * calloc(size_t __nmemb, size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_pp "extern char * secure_getenv(const char *) __attribute__((nothrow, nonnull(1)));"
c_proto extern char * secure_getenv(const char * __name);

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

c_pp "extern int rename(const char *, const char *) __attribute__((nothrow));"
c_proto extern int rename(const char * __old, const char * __new);

c_pp "extern int fclose(FILE *) __attribute__((nonnull(1)));"
c_proto extern int fclose(FILE * __stream);

c_pp "extern FILE * fopen(const char *restrict, const char *restrict) __attribute__((malloc));"
c_proto extern FILE * fopen(const char * __filename, const char * __modes);

c_pp "extern int fprintf(FILE *restrict, const char *restrict, ...) __attribute__((nonnull(1)));"
c_proto extern int fprintf(FILE * __stream, const char * __format, ...);

c_pp "extern int asprintf(char **restrict, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int asprintf(char * * __ptr, const char * __fmt, ...);

c_pp "extern int fileno(FILE *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int fileno(FILE * __stream);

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

c_proto extern int fcntl(int __fd, int __cmd, ...);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_pp "extern int access(const char *, int) __attribute__((nothrow, nonnull(1)));"
c_proto extern int access(const char * __name, int __type);

c_pp "extern __uid_t getuid(void) __attribute__((nothrow));"
c_proto extern __uid_t getuid(void);

c_pp "extern int link(const char *, const char *) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern int link(const char * __from, const char * __to);

c_pp "extern int unlink(const char *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int unlink(const char * __name);

c_pp "extern void sync(void) __attribute__((nothrow));"
c_proto extern void sync(void);

c_typedef char k5_os_nothread_mutex;

c_fn static inline int k5_os_nothread_mutex_finish_init(k5_os_nothread_mutex * m) {
  return 0;
}

c_fn static inline int k5_os_nothread_mutex_init(k5_os_nothread_mutex * m) {
  return 0;
}

c_fn static inline int k5_os_nothread_mutex_destroy(k5_os_nothread_mutex * m) {
  return 0;
}

c_fn static inline int k5_os_nothread_mutex_lock(k5_os_nothread_mutex * m) {
  return 0;
}

c_fn static inline int k5_os_nothread_mutex_unlock(k5_os_nothread_mutex * m) {
  return 0;
}

c_typedef unsigned char k5_os_nothread_once_t;

c_pp "extern time_t time(time_t *) __attribute__((nothrow));"
c_proto extern time_t time(time_t * __timer);

c_enum {
  PTHREAD_MUTEX_TIMED_NP,
  PTHREAD_MUTEX_RECURSIVE_NP,
  PTHREAD_MUTEX_ERRORCHECK_NP,
  PTHREAD_MUTEX_ADAPTIVE_NP,
  PTHREAD_MUTEX_NORMAL = 0,
  PTHREAD_MUTEX_RECURSIVE = 1,
  PTHREAD_MUTEX_ERRORCHECK = 2,
  PTHREAD_MUTEX_DEFAULT = 0,
  PTHREAD_MUTEX_FAST_NP = 0
};

c_typedef struct {
  pthread_once_t o;
  k5_os_nothread_once_t n;
} k5_once_t;

c_proto int k5_once(k5_once_t * once, void (*fn)(void));

c_typedef pthread_mutex_t k5_os_mutex;

c_proto int k5_os_mutex_init(k5_os_mutex * m);

c_proto int k5_os_mutex_destroy(k5_os_mutex * m);

c_proto int k5_os_mutex_lock(k5_os_mutex * m);

c_proto int k5_os_mutex_unlock(k5_os_mutex * m);

c_typedef k5_os_mutex k5_mutex_t;

c_fn static inline int k5_mutex_init(k5_mutex_t * m) {
  return k5_os_mutex_init(m);
}

c_fn static inline int k5_mutex_finish_init(k5_mutex_t * m) {
  return (0);
}

c_fn static inline void k5_mutex_lock(k5_mutex_t * m) {
  int r = k5_os_mutex_lock(m);
  if (r != 0) {
    fprintf(stderr, "k5_mutex_lock: Received error %d (%s)\x0a", r, strerror(r));
  }
  ((void)(sizeof((__assert_single_arg(r == 0)))), __c_stmt_expr({ if (r == 0) { } else __assert_fail("r == 0", "../../include/k5-thread.h", 376, __PRETTY_FUNCTION__); }));
}

c_fn static inline void k5_mutex_unlock(k5_mutex_t * m) {
  int r = k5_os_mutex_unlock(m);
  if (r != 0) {
    fprintf(stderr, "k5_mutex_unlock: Received error %d (%s)\x0a", r, strerror(r));
  }
  ((void)(sizeof((__assert_single_arg(r == 0)))), __c_stmt_expr({ if (r == 0) { } else __assert_fail("r == 0", "../../include/k5-thread.h", 388, __PRETTY_FUNCTION__); }));
}

c_typedef struct {
  k5_once_t once;
  int error;
  int did_run;
  void (*fn)(void);
} k5_init_t;

c_struct c2lean_cast_1 {
  uint16_t i;
} c_packed;

c_fn static inline void store_16_be(unsigned int val, void * vp) {
  unsigned char * p = (unsigned char *)vp;
  (((struct c2lean_cast_1 *)(p))->i = (__bswap_16(val)));
}

c_struct c2lean_cast_2 {
  uint32_t i;
} c_packed;

c_fn static inline void store_32_be(unsigned int val, void * vp) {
  unsigned char * p = (unsigned char *)vp;
  (((struct c2lean_cast_2 *)(p))->i = (__bswap_32(val)));
}

c_struct c2lean_cast_3 {
  uint64_t i;
} c_packed;

c_fn static inline void store_64_be(uint64_t val, void * vp) {
  unsigned char * p = (unsigned char *)vp;
  (((struct c2lean_cast_3 *)(p))->i = (__bswap_64(val)));
}

c_fn static inline unsigned short load_16_be(const void * cvp) {
  const unsigned char * p = (const unsigned char *)cvp;
  return __bswap_16((((const struct c2lean_cast_1 *)(p))->i));
}

c_fn static inline unsigned int load_32_be(const void * cvp) {
  const unsigned char * p = (const unsigned char *)cvp;
  return __bswap_32((((const struct c2lean_cast_2 *)(p))->i));
}

c_fn static inline uint64_t load_64_be(const void * cvp) {
  const unsigned char * p = (const unsigned char *)cvp;
  return __bswap_64((((const struct c2lean_cast_3 *)(p))->i));
}

c_fn static inline void store_16_le(unsigned int val, void * vp) {
  unsigned char * p = (unsigned char *)vp;
  (((struct c2lean_cast_1 *)(p))->i = (val));
}

c_fn static inline void store_32_le(unsigned int val, void * vp) {
  unsigned char * p = (unsigned char *)vp;
  (((struct c2lean_cast_2 *)(p))->i = (val));
}

c_fn static inline void store_64_le(uint64_t val, void * vp) {
  unsigned char * p = (unsigned char *)vp;
  (((struct c2lean_cast_3 *)(p))->i = (val));
}

c_fn static inline unsigned short load_16_le(const void * cvp) {
  const unsigned char * p = (const unsigned char *)cvp;
  return (((const struct c2lean_cast_1 *)(p))->i);
}

c_fn static inline unsigned int load_32_le(const void * cvp) {
  const unsigned char * p = (const unsigned char *)cvp;
  return (((const struct c2lean_cast_2 *)(p))->i);
}

c_fn static inline uint64_t load_64_le(const void * cvp) {
  const unsigned char * p = (const unsigned char *)cvp;
  return (((const struct c2lean_cast_3 *)(p))->i);
}

c_fn static inline void store_16_n(unsigned int val, void * vp) {
  uint16_t n = val;
  memcpy(vp, &n, 2);
}

c_fn static inline void store_32_n(unsigned int val, void * vp) {
  uint32_t n = val;
  memcpy(vp, &n, 4);
}

c_fn static inline void store_64_n(uint64_t val, void * vp) {
  uint64_t n = val;
  memcpy(vp, &n, 8);
}

c_fn static inline unsigned short load_16_n(const void * p) {
  uint16_t n;
  memcpy(&n, p, 2);
  return n;
}

c_fn static inline unsigned int load_32_n(const void * p) {
  uint32_t n;
  memcpy(&n, p, 4);
  return n;
}

c_fn static inline uint64_t load_64_n(const void * p) {
  uint64_t n;
  memcpy(&n, p, 8);
  return n;
}

c_fn static inline uint64_t k5_htonll(uint64_t val) {
  return __bswap_64(val);
}

c_fn static inline uint64_t k5_ntohll(uint64_t val) {
  return k5_htonll(val);
}

c_typedef long errcode_t;

c_struct error_table {
  const char *const * msgs;
  long base;
  unsigned int n_msgs;
};

c_proto extern errcode_t add_error_table(const struct error_table * arg0);

c_proto extern errcode_t remove_error_table(const struct error_table * arg0);

c_typedef char * profile_filespec_t;

c_typedef const char * const_profile_filespec_t;

c_global extern const struct error_table et_prof_error_table;

c_typedef long prf_magic_t;

c_fwd struct profile_node;

c_struct _prf_data_t {
  prf_magic_t magic;
  k5_mutex_t lock;
  struct profile_node * root;
  time_t last_stat;
  time_t timestamp;
  unsigned long frac_ts;
  int flags;
  int upd_serial;
  size_t fslen;
  union {
    double d;
    void * p;
    uint64_t ll;
    k5_mutex_t m;
  } pad;
  int refcount;
  struct _prf_data_t * next;
  const char filespec[15];
};

c_typedef struct _prf_data_t * prf_data_t;

c_proto prf_data_t profile_make_prf_data(const char * arg0);

c_struct _prf_file_t {
  prf_magic_t magic;
  struct _prf_data_t * data;
  struct _prf_file_t * next;
};

c_typedef struct _prf_file_t * prf_file_t;

c_proto errcode_t profile_parse_file(FILE * f, struct profile_node * * root, char * * ret_modspec);

c_proto errcode_t profile_process_directory(const char * dirname, struct profile_node * * root);

c_proto errcode_t profile_write_tree_file(struct profile_node * root, FILE * dstfile);

c_proto errcode_t profile_write_tree_to_buffer(struct profile_node * root, char * * buf);

c_proto void profile_free_node(struct profile_node * relation);

c_proto errcode_t profile_create_node(const char * name, const char * value, struct profile_node * * ret_node);

c_proto struct profile_node * profile_copy_node(struct profile_node * oldnode);

c_proto errcode_t profile_open_file(const_profile_filespec_t file, prf_file_t * ret_prof, char * * ret_modspec);

c_proto prf_file_t profile_open_memory(void);

c_proto errcode_t profile_update_file_data(prf_data_t profile, char * * ret_modspec);

c_proto errcode_t profile_update_file_data_locked(prf_data_t data, char * * ret_modspec);

c_proto errcode_t profile_flush_file_data(prf_data_t data);

c_proto errcode_t profile_flush_file_data_to_file(prf_data_t data, const char * outfile);

c_proto errcode_t profile_flush_file_data_to_buffer(prf_data_t data, char * * bufp);

c_proto prf_file_t profile_copy_file(prf_file_t oldfile);

c_proto void profile_free_file(prf_file_t profile);

c_proto errcode_t profile_close_file(prf_file_t profile);

c_proto int profile_file_is_writable(prf_file_t profile);

c_proto void profile_dereference_data(prf_data_t arg0);

c_proto void profile_dereference_data_locked(prf_data_t arg0);

c_proto void profile_lock_global(void);

c_proto void profile_unlock_global(void);

c_pp "extern int stat(const char *restrict, struct stat *restrict) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern int stat(const char * __file, struct stat * __buf);

c_struct passwd {
  char * pw_name;
  char * pw_passwd;
  __uid_t pw_uid;
  __gid_t pw_gid;
  char * pw_gecos;
  char * pw_dir;
  char * pw_shell;
};

c_pp "extern int getpwuid_r(__uid_t, struct passwd *restrict, char *restrict, size_t, struct passwd **restrict) __attribute__((nonnull(2, 3, 5)));"
c_proto extern int getpwuid_r(__uid_t __uid, struct passwd * __resultbuf, char * __buffer, size_t __buflen, struct passwd * * __result);

c_struct global_shared_profile_data {
  prf_data_t trees;
  k5_mutex_t mutex;
};

c_global static struct global_shared_profile_data krb5int_profile_shared_data = { 0, { .__data = { 0, 0, 0, 0, PTHREAD_MUTEX_TIMED_NP, 0, 0, { ((void *)0), ((void *)0) } } } };

c_proto static int profile_library_initializer(void);

c_proto static void profile_library_initializer__aux(void);

c_global static k5_init_t profile_library_initializer__once = { { 0, 2 }, 0, 0, profile_library_initializer__aux };

c_fn static void profile_library_initializer__aux(void) {
  profile_library_initializer__once.did_run = 1;
  profile_library_initializer__once.error = profile_library_initializer();
}

c_proto static void profile_library_finalizer(void);

c_fn static int profile_library_initializer(void) {
  add_error_table(&et_prof_error_table);
  return k5_mutex_finish_init(&(krb5int_profile_shared_data.mutex));
}

c_pp "__attribute__((unused))"
c_fn static void profile_library_finalizer(void) {
  if (!(profile_library_initializer__once.did_run && profile_library_initializer__once.error == 0) || (0)) {
    return;
  }
  (k5_os_mutex_destroy(&(krb5int_profile_shared_data.mutex)));
  remove_error_table(&et_prof_error_table);
}

c_proto static void profile_free_file_data(prf_data_t arg0);

c_fn static int rw_access(const_profile_filespec_t filespec) {
  if (access(filespec, 2) == 0)
    return 1;
  else
    return 0;
}

c_fn static int r_access(const_profile_filespec_t filespec) {
  if (access(filespec, 4) == 0)
    return 1;
  else
    return 0;
}

c_fn int profile_file_is_writable(prf_file_t profile) {
  if (profile && profile->data) {
    return rw_access(profile->data->filespec);
  } else {
    return 0;
  }
}

c_fn prf_data_t profile_make_prf_data(const char * filename) {
  prf_data_t d;
  size_t len;
  size_t flen;
  size_t slen;
  char * fcopy;
  flen = strlen(filename);
  slen = __builtin_offsetof(struct _prf_data_t, filespec);
  len = slen + flen + 1;
  if (len < (sizeof(struct _prf_data_t)))
    len = (sizeof(struct _prf_data_t));
  d = malloc(len);
  if (d == ((void *)0))
    return ((void *)0);
  memset(d, 0, len);
  fcopy = (char *)d + slen;
  ((void)(sizeof((__assert_single_arg(fcopy == d->filespec)))), __c_stmt_expr({ if (fcopy == d->filespec) { } else __assert_fail("fcopy == d->filespec", "prof_file.c", 155, __PRETTY_FUNCTION__); }));
  strlcpy(fcopy, filename, flen + 1);
  d->refcount = 1;
  d->magic = (-1429577698L);
  d->root = ((void *)0);
  d->next = ((void *)0);
  d->fslen = flen;
  if (k5_mutex_init(&d->lock) != 0) {
    free(d);
    return ((void *)0);
  }
  return d;
}

c_fn errcode_t profile_open_file(const_profile_filespec_t filespec, prf_file_t * ret_prof, char * * ret_modspec) {
  prf_file_t prf;
  errcode_t retval;
  char * home_env = 0;
  prf_data_t data;
  char * expanded_filename;
  retval = (__c_stmt_expr({ k5_init_t * k5int_i = (&profile_library_initializer__once); int k5int_err = k5_once(&k5int_i->once, k5int_i->fn); (k5int_err ? k5int_err : (((void)(sizeof((__assert_single_arg(k5int_i->did_run != 0)))), __c_stmt_expr({ if (k5int_i->did_run != 0) { } else __assert_fail("k5int_i->did_run != 0", "prof_file.c", 178, __PRETTY_FUNCTION__); })), k5int_i->error)); }));
  if (retval)
    return retval;
  prf = malloc((sizeof(struct _prf_file_t)));
  if (!prf)
    return 12;
  memset(prf, 0, (sizeof(struct _prf_file_t)));
  prf->magic = (-1429577703L);
  if (filespec[0] == '~' && filespec[1] == '/') {
    home_env = secure_getenv("HOME");
    if (home_env == ((void *)0)) {
      uid_t uid;
      struct passwd * pw;
      struct passwd pwx;
      char pwbuf[8192];
      uid = getuid();
      if (!(getpwuid_r(uid, &pwx, pwbuf, (sizeof((pwbuf))), &pw) == 0 ? (*(&pw) == ((void *)0) ? -1 : 0) : -1) && pw != ((void *)0) && pw->pw_dir[0] != 0)
        home_env = pw->pw_dir;
    }
  }
  if (home_env) {
    if (asprintf(&expanded_filename, "%s%s", home_env, filespec + 1) < 0)
      expanded_filename = 0;
  } else
    expanded_filename = strdup(filespec);
  if (expanded_filename == 0) {
    free(prf);
    return 12;
  }
  k5_mutex_lock(&(krb5int_profile_shared_data.mutex));
  for (data = (krb5int_profile_shared_data.trees); data; data = data->next) {
    if (!strcmp(data->filespec, expanded_filename) && r_access(data->filespec))
      break;
  }
  if (data) {
    data->refcount++;
    k5_mutex_unlock(&(krb5int_profile_shared_data.mutex));
    k5_mutex_lock(&data->lock);
    data->last_stat = 0;
    retval = profile_update_file_data_locked(data, ((void *)0));
    k5_mutex_unlock(&data->lock);
    free(expanded_filename);
    if (retval) {
      profile_dereference_data(data);
      free(prf);
      return retval;
    }
    prf->data = data;
    *ret_prof = prf;
    return 0;
  }
  k5_mutex_unlock(&(krb5int_profile_shared_data.mutex));
  data = profile_make_prf_data(expanded_filename);
  if (data == ((void *)0)) {
    free(prf);
    free(expanded_filename);
    return 12;
  }
  free(expanded_filename);
  prf->data = data;
  retval = profile_update_file_data((prf)->data, ret_modspec);
  if (retval) {
    profile_close_file(prf);
    return retval;
  }
  k5_mutex_lock(&(krb5int_profile_shared_data.mutex));
  data->flags |= 4;
  data->next = (krb5int_profile_shared_data.trees);
  (krb5int_profile_shared_data.trees) = data;
  k5_mutex_unlock(&(krb5int_profile_shared_data.mutex));
  *ret_prof = prf;
  return 0;
}

c_fn prf_file_t profile_open_memory(void) {
  struct profile_node * root = ((void *)0);
  prf_file_t file = ((void *)0);
  prf_data_t data;
  file = calloc(1, (sizeof((*file))));
  if (file == ((void *)0))
    goto errout;
  file->magic = (-1429577703L);
  if (profile_create_node("(root)", ((void *)0), &root) != 0)
    goto errout;
  data = profile_make_prf_data("");
  if (data == ((void *)0))
    goto errout;
  data->root = root;
  data->flags = 1 | 2;
  file->data = data;
  file->next = ((void *)0);
  return file;
  errout:
  free(file);
  if (root != ((void *)0))
    profile_free_node(root);
  return ((void *)0);
}

c_fn errcode_t profile_update_file_data_locked(prf_data_t data, char * * ret_modspec) {
  errcode_t retval;
  struct stat st;
  unsigned long frac;
  time_t now;
  FILE * f;
  int isdir = 0;
  if ((data->flags & 1) && data->root != ((void *)0))
    return 0;
  if (data->flags & 2)
    return 0;
  now = time(0);
  if (now == data->last_stat && data->root != ((void *)0)) {
    return 0;
  }
  if (stat(data->filespec, &st)) {
    return (*__errno_location());
  }
  data->last_stat = now;
  frac = st.st_mtim.tv_nsec;
  if (st.st_mtim.tv_sec == data->timestamp && frac == data->frac_ts && data->root != ((void *)0)) {
    return 0;
  }
  if (data->root) {
    profile_free_node(data->root);
    data->root = 0;
  }
  if ((st.st_mode & 61440) != 32768)
    data->flags |= 1;
  isdir = ((((st.st_mode)) & 61440) == (16384));
  if (!isdir) {
    (*__errno_location()) = 0;
    f = fopen(data->filespec, "r");
    if (f == ((void *)0))
      return ((*__errno_location()) != 0) ? (*__errno_location()) : 2;
    ((void)fcntl((fileno(f)), 2, 1));
  }
  data->upd_serial++;
  if (isdir) {
    retval = profile_process_directory(data->filespec, &data->root);
  } else {
    retval = profile_parse_file(f, &data->root, ret_modspec);
    (void)fclose(f);
  }
  if (retval) {
    return retval;
  }
  ((void)(sizeof((__assert_single_arg(data->root != ((void *)0))))), __c_stmt_expr({ if (data->root != ((void *)0)) { } else __assert_fail("data->root != NULL", "prof_file.c", 378, __PRETTY_FUNCTION__); }));
  data->timestamp = st.st_mtim.tv_sec;
  data->frac_ts = frac;
  return 0;
}

c_fn errcode_t profile_update_file_data(prf_data_t data, char * * ret_modspec) {
  errcode_t retval;
  k5_mutex_lock(&data->lock);
  retval = profile_update_file_data_locked(data, ret_modspec);
  k5_mutex_unlock(&data->lock);
  return retval;
}

c_fn static int make_hard_link(const char * oldpath, const char * newpath) {
  return link(oldpath, newpath);
}

c_fn static errcode_t write_data_to_file(prf_data_t data, const char * outfile, int can_create) {
  FILE * f;
  profile_filespec_t new_file;
  profile_filespec_t old_file;
  errcode_t retval = 0;
  if (data->root == ((void *)0))
    return 2;
  retval = 12;
  new_file = old_file = 0;
  if (asprintf(&new_file, "%s.$$$", outfile) < 0) {
    new_file = ((void *)0);
    goto errout;
  }
  if (asprintf(&old_file, "%s.bak", outfile) < 0) {
    old_file = ((void *)0);
    goto errout;
  }
  (*__errno_location()) = 0;
  f = fopen(new_file, "w");
  if (!f) {
    retval = (*__errno_location());
    if (retval == 0)
      retval = (-1429577702L);
    goto errout;
  }
  ((void)fcntl((fileno(f)), 2, 1));
  profile_write_tree_file(data->root, f);
  if (fclose(f) != 0) {
    retval = (*__errno_location());
    goto errout;
  }
  unlink(old_file);
  if (make_hard_link(outfile, old_file) == 0) {
    if (rename(new_file, outfile)) {
      retval = (*__errno_location());
      goto errout;
    }
  } else
    if ((*__errno_location()) == 2 && can_create) {
      if (rename(new_file, outfile)) {
        retval = (*__errno_location());
        goto errout;
      }
    } else {
      sync();
      if (rename(outfile, old_file)) {
        retval = (*__errno_location());
        goto errout;
      }
      if (rename(new_file, outfile)) {
        retval = (*__errno_location());
        rename(old_file, outfile);
        goto errout;
      }
    }
  retval = 0;
  errout:
  if (new_file)
    free(new_file);
  if (old_file)
    free(old_file);
  return retval;
}

c_fn errcode_t profile_flush_file_data_to_buffer(prf_data_t data, char * * bufp) {
  errcode_t retval;
  k5_mutex_lock(&data->lock);
  if (data->root == ((void *)0)) {
    k5_mutex_unlock(&data->lock);
    *bufp = ((void *)0);
    return 2;
  }
  retval = profile_write_tree_to_buffer(data->root, bufp);
  k5_mutex_unlock(&data->lock);
  return retval;
}

c_fn errcode_t profile_flush_file_data(prf_data_t data) {
  errcode_t retval = 0;
  if (!data || data->magic != (-1429577698L))
    return (-1429577698L);
  if (*data->filespec == '\x00')
    return 0;
  k5_mutex_lock(&data->lock);
  if ((data->flags & 2) == 0) {
    k5_mutex_unlock(&data->lock);
    return 0;
  }
  retval = write_data_to_file(data, data->filespec, 0);
  data->flags &= ~2;
  k5_mutex_unlock(&data->lock);
  return retval;
}

c_fn errcode_t profile_flush_file_data_to_file(prf_data_t data, const char * outfile) {
  errcode_t retval = 0;
  if (!data || data->magic != (-1429577698L))
    return (-1429577698L);
  k5_mutex_lock(&data->lock);
  retval = write_data_to_file(data, outfile, 1);
  k5_mutex_unlock(&data->lock);
  return retval;
}

c_fn void profile_dereference_data(prf_data_t data) {
  k5_mutex_lock(&(krb5int_profile_shared_data.mutex));
  profile_dereference_data_locked(data);
  k5_mutex_unlock(&(krb5int_profile_shared_data.mutex));
}

c_fn void profile_dereference_data_locked(prf_data_t data) {
  data->refcount.-;
  if (data->refcount == 0)
    profile_free_file_data(data);
}

c_fn void profile_lock_global(void) {
  k5_mutex_lock(&(krb5int_profile_shared_data.mutex));
}

c_fn void profile_unlock_global(void) {
  k5_mutex_unlock(&(krb5int_profile_shared_data.mutex));
}

c_fn prf_file_t profile_copy_file(prf_file_t oldfile) {
  prf_file_t file;
  file = calloc(1, (sizeof((*file))));
  if (file == ((void *)0))
    return ((void *)0);
  file->magic = (-1429577703L);
  if (oldfile->data->flags & 4) {
    profile_lock_global();
    oldfile->data->refcount++;
    profile_unlock_global();
    file->data = oldfile->data;
    return file;
  }
  file->data = profile_make_prf_data(oldfile->data->filespec);
  if (file->data == ((void *)0)) {
    free(file);
    return ((void *)0);
  }
  k5_mutex_lock(&oldfile->data->lock);
  file->data->flags = oldfile->data->flags;
  file->data->last_stat = oldfile->data->last_stat;
  file->data->frac_ts = oldfile->data->frac_ts;
  file->data->root = (oldfile->data->root != ((void *)0)) ? profile_copy_node(oldfile->data->root) : ((void *)0);
  k5_mutex_unlock(&oldfile->data->lock);
  if (file->data->root == ((void *)0)) {
    profile_free_file(file);
    return ((void *)0);
  }
  return file;
}

c_fn void profile_free_file(prf_file_t prf) {
  profile_dereference_data(prf->data);
  free(prf);
}

c_fn static void profile_free_file_data(prf_data_t data) {
  if (data->flags & 4) {
    if ((krb5int_profile_shared_data.trees) == data)
      (krb5int_profile_shared_data.trees) = data->next;
    else {
      prf_data_t prev;
      prf_data_t next;
      prev = (krb5int_profile_shared_data.trees);
      next = prev->next;
      while (next) {
        if (next == data) {
          prev->next = next->next;
          break;
        }
        prev = next;
        next = next->next;
      }
    }
  }
  if (data->root)
    profile_free_node(data->root);
  data->magic = 0;
  (k5_os_mutex_destroy(&data->lock));
  free(data);
}

c_fn errcode_t profile_close_file(prf_file_t prf) {
  errcode_t retval;
  retval = (((prf) && (prf)->magic == (-1429577703L)) ? profile_flush_file_data((prf)->data) : (-1429577703L));
  profile_free_file(prf);
  return retval;
}

c_tu_end sourceTU

end Krb5.UtilProfile.ProfFile
