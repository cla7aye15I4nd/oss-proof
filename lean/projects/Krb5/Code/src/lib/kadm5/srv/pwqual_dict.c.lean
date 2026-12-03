import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibKadm5Srv.PwqualDict

open C99

c_tu_begin sourceTU "src/lib/kadm5/srv/pwqual_dict.c"


c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_proto extern _Bool __assert_single_arg(_Bool arg0);

c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memchr(const void *, int, size_t) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern void * memchr(const void * __s, int __c, size_t __n);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_pp "extern char * strerror(int) __attribute__((nothrow));"
c_proto extern char * strerror(int __errnum);

c_pp "extern int strcasecmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcasecmp(const char * __s1, const char * __s2);

c_typedef unsigned short __uint16_t;

c_typedef int __int32_t;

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

c_typedef long __ssize_t;

c_typedef long __syscall_slong_t;

c_typedef __int32_t int32_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef __ssize_t ssize_t;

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

c_typedef union {
  struct __pthread_mutex_s __data;
  char __size[40];
  long __align;
} pthread_mutex_t;

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_typedef int (*__compar_fn_t)(const void *, const void *);

c_pp "extern void * bsearch(const void *, const void *, size_t, size_t, __compar_fn_t) __attribute__((nonnull(1, 2, 5)));"
c_proto extern void * bsearch(const void * __key, const void * __base, size_t __nmemb, size_t __size, __compar_fn_t __compar);

c_pp "extern inline void * bsearch(const void *, const void *, size_t, size_t, __compar_fn_t) __attribute__((nonnull(1, 2, 5), gnu_inline));"
c_pp "extern inline __attribute__((gnu_inline)) void * bsearch(const void * __key, const void * __base, size_t __nmemb, size_t __size, __compar_fn_t __compar) {"
c_pp "  size_t __l, __u, __idx;"
c_pp "  const void * __p;"
c_pp "  int __comparison;"
c_pp "  __l = 0;"
c_pp "  __u = __nmemb;"
c_pp "  while (__l < __u) {"
c_pp "    __idx = (__l + __u) / 2;"
c_pp "    __p = (const void *)(((const char *)__base) + (__idx * __size));"
c_pp "    __comparison = (*__compar)(__key, __p);"
c_pp "    if (__comparison < 0)"
c_pp "      __u = __idx;"
c_pp "    else if (__comparison > 0)"
c_pp "      __l = __idx + 1;"
c_pp "    else {"
c_pp "      return (void *)__p;"
c_pp "    }"
c_pp "  }"
c_pp "  return ((void *)0);"
c_pp "}"

c_pp "extern void qsort(void *, size_t, size_t, __compar_fn_t) __attribute__((nonnull(1, 4)));"
c_proto extern void qsort(void * __base, size_t __nmemb, size_t __size, __compar_fn_t __compar);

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

c_pp "extern int fprintf(FILE *restrict, const char *restrict, ...) __attribute__((nonnull(1)));"
c_proto extern int fprintf(FILE * __stream, const char * __format, ...);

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

c_pp "extern int open(const char *, int, ...) __attribute__((nonnull(1)));"
c_proto extern int open(const char * __file, int __oflag, ...);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_proto extern int close(int __fd);

c_proto extern ssize_t read(int __fd, void * __buf, size_t __nbytes);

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

c_typedef pthread_mutex_t k5_os_mutex;

c_proto int k5_os_mutex_init(k5_os_mutex * m);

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
  ((void)(sizeof((__assert_single_arg(r == 0)))), __c_stmt_expr({ if (r == 0) { } else __assert_fail("r == 0", "../../../include/k5-thread.h", 376, __PRETTY_FUNCTION__); }));
}

c_fn static inline void k5_mutex_unlock(k5_mutex_t * m) {
  int r = k5_os_mutex_unlock(m);
  if (r != 0) {
    fprintf(stderr, "k5_mutex_unlock: Received error %d (%s)\x0a", r, strerror(r));
  }
  ((void)(sizeof((__assert_single_arg(r == 0)))), __c_stmt_expr({ if (r == 0) { } else __assert_fail("r == 0", "../../../include/k5-thread.h", 388, __PRETTY_FUNCTION__); }));
}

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

c_pp "extern char * dcgettext(const char *, const char *, int) __attribute__((nothrow));"
c_proto extern char * dcgettext(const char * __domainname, const char * __msgid, int __category);

c_typedef int32_t krb5_int32;

c_typedef krb5_int32 krb5_error_code;

c_typedef krb5_error_code krb5_magic;

c_struct _krb5_data {
  krb5_magic magic;
  unsigned int length;
  char * data;
};

c_typedef struct _krb5_data krb5_data;

c_struct krb5_principal_data {
  krb5_magic magic;
  krb5_data realm;
  krb5_data * data;
  krb5_int32 length;
  krb5_int32 type;
};

c_typedef struct krb5_principal_data krb5_principal_data;

c_typedef krb5_principal_data * krb5_principal;

c_fwd struct _krb5_context;

c_typedef struct _krb5_context * krb5_context;

c_fwd struct krb5_plugin_vtable_st;

c_typedef struct krb5_plugin_vtable_st * krb5_plugin_vtable;

c_fwd struct krb5_pwqual_moddata_st;

c_typedef struct krb5_pwqual_moddata_st * krb5_pwqual_moddata;

c_typedef krb5_error_code (*krb5_pwqual_open_fn)(krb5_context, const char *, krb5_pwqual_moddata *);

c_typedef krb5_error_code (*krb5_pwqual_check_fn)(krb5_context, krb5_pwqual_moddata, const char *, const char *, krb5_principal, const char * *);

c_typedef void (*krb5_pwqual_close_fn)(krb5_context, krb5_pwqual_moddata);

c_struct krb5_pwqual_vtable_st {
  const char * name;
  krb5_pwqual_open_fn open;
  krb5_pwqual_check_fn check;
  krb5_pwqual_close_fn close;
};

c_typedef struct krb5_pwqual_vtable_st * krb5_pwqual_vtable;

c_pp "extern int fstat(int, struct stat *) __attribute__((nothrow, nonnull(2)));"
c_proto extern int fstat(int __fd, struct stat * __buf);

c_proto int krb5_klog_syslog(int arg0, const char * arg1, ...);

c_proto krb5_error_code pwqual_dict_initvt(krb5_context context, int maj_ver, int min_ver, krb5_plugin_vtable vtable);

c_struct dict_moddata_st {
  char * * word_list;
  char * word_block;
  unsigned int word_count;
};

c_typedef struct dict_moddata_st * dict_moddata;

c_fn static int word_compare(const void * s1, const void * s2) {
  return (strcasecmp(*(const char * *)s1, *(const char * *)s2));
}

c_fn static int init_dict(dict_moddata dict, const char * dict_file) {
  int fd;
  size_t len;
  size_t i;
  char * p;
  char * t;
  struct stat sb;
  if (dict_file == ((void *)0)) {
    krb5_klog_syslog(6, dcgettext("mit-krb5", "No dictionary file specified, continuing without one.", 5));
    return 0;
  }
  if ((fd = open(dict_file, 0)) == -1) {
    if ((*__errno_location()) == 2) {
      krb5_klog_syslog(3, dcgettext("mit-krb5", "WARNING!  Cannot find dictionary file %s, continuing without one.", 5), dict_file);
      return 0;
    } else
      return (*__errno_location());
  }
  ((void)fcntl((fd), 2, 1));
  if (fstat(fd, &sb) == -1) {
    close(fd);
    return (*__errno_location());
  }
  dict->word_block = malloc(sb.st_size + 1);
  if (dict->word_block == ((void *)0)) {
    (void)close(fd);
    return 12;
  }
  if (read(fd, dict->word_block, sb.st_size) != sb.st_size) {
    (void)close(fd);
    return (*__errno_location());
  }
  (void)close(fd);
  dict->word_block[sb.st_size] = '\x00';
  p = dict->word_block;
  len = sb.st_size;
  while (len > 0 && (t = memchr(p, '\x0a', len)) != ((void *)0)) {
    *t = '\x00';
    len -= t - p + 1;
    p = t + 1;
    dict->word_count++;
  }
  if ((dict->word_list = malloc(dict->word_count * (sizeof(char *)))) == ((void *)0))
    return 12;
  p = dict->word_block;
  for (i = 0; i < dict->word_count; i++) {
    dict->word_list[i] = p;
    p += strlen(p) + 1;
  }
  qsort(dict->word_list, dict->word_count, (sizeof(char *)), word_compare);
  return 0;
}

c_fn static void destroy_dict(dict_moddata dict) {
  if (dict == ((void *)0))
    return;
  free(dict->word_list);
  free(dict->word_block);
  free(dict);
  return;
}

c_fn static krb5_error_code dict_open(krb5_context context, const char * dict_file, krb5_pwqual_moddata * data) {
  krb5_error_code ret;
  dict_moddata dict;
  *data = ((void *)0);
  dict = malloc((sizeof((*dict))));
  if (dict == ((void *)0))
    return 12;
  dict->word_list = ((void *)0);
  dict->word_block = ((void *)0);
  dict->word_count = 0;
  ret = init_dict(dict, dict_file);
  if (ret != 0) {
    destroy_dict(dict);
    return ret;
  }
  *data = (krb5_pwqual_moddata)dict;
  return 0;
}

c_fn static krb5_error_code dict_check(krb5_context context, krb5_pwqual_moddata data, const char * password, const char * policy_name, krb5_principal princ, const char * * languages) {
  dict_moddata dict = (dict_moddata)data;
  if (policy_name == ((void *)0))
    return 0;
  if (dict->word_list != ((void *)0) && bsearch(&password, dict->word_list, dict->word_count, (sizeof(char *)), word_compare) != ((void *)0))
    return (43787544L);
  return 0;
}

c_fn static void dict_close(krb5_context context, krb5_pwqual_moddata data) {
  destroy_dict((dict_moddata)data);
}

c_fn krb5_error_code pwqual_dict_initvt(krb5_context context, int maj_ver, int min_ver, krb5_plugin_vtable vtable) {
  krb5_pwqual_vtable vt;
  if (maj_ver != 1)
    return (-1750600192L);
  vt = (krb5_pwqual_vtable)vtable;
  vt->name = "dict";
  vt->open = dict_open;
  vt->check = dict_check;
  vt->close = dict_close;
  return 0;
}

c_tu_end sourceTU

end Krb5.LibKadm5Srv.PwqualDict
