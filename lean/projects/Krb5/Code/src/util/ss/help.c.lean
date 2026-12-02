import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.UtilSs.Help

open C99

c_tu_begin sourceTU "src/util/ss/help.c"


c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_typedef int __pid_t;

c_typedef unsigned long size_t;

c_fn static inline __uint16_t __bswap_16(__uint16_t __bsx) {
  return ((__uint16_t)((((__bsx) >> 8) & 255) | (((__bsx) & 255) << 8)));
}

c_fn static inline __uint32_t __bswap_32(__uint32_t __bsx) {
  return ((((__bsx) & 4278190080U) >> 24) | (((__bsx) & 16711680U) >> 8) | (((__bsx) & 65280U) << 8) | (((__bsx) & 255U) << 24));
}

c_fn static inline __uint64_t __bswap_64(__uint64_t __bsx) {
  return ((((__bsx) & 18374686479671623680ULL) >> 56) | (((__bsx) & 71776119061217280ULL) >> 40) | (((__bsx) & 280375465082880ULL) >> 24) | (((__bsx) & 1095216660480ULL) >> 8) | (((__bsx) & 4278190080ULL) << 8) | (((__bsx) & 16711680ULL) << 24) | (((__bsx) & 65280ULL) << 40) | (((__bsx) & 255ULL) << 56));
}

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

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_pp "extern int open(const char *, int, ...) __attribute__((nonnull(1)));"
c_proto extern int open(const char * __file, int __oflag, ...);

c_proto extern __pid_t wait(int * __stat_loc);

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern char * strncpy(char *restrict, const char *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern char * strncpy(char * __dest, const char * __src, size_t __n);

c_pp "extern char * strncat(char *restrict, const char *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern char * strncat(char * __dest, const char * __src, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern char * strdup(const char *) __attribute__((nothrow, malloc, nonnull(1)));"
c_proto extern char * strdup(const char * __s);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_pp "extern char * strerror(int) __attribute__((nothrow));"
c_proto extern char * strerror(int __errnum);

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_pp "extern void * realloc(void *, size_t) __attribute__((nothrow));"
c_proto extern void * realloc(void * __ptr, size_t __size);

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

c_pp "extern int snprintf(char *restrict, size_t, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int snprintf(char * __s, size_t __maxlen, const char * __format, ...);

c_proto extern int close(int __fd);

c_pp "extern int dup2(int, int) __attribute__((nothrow));"
c_proto extern int dup2(int __fd, int __fd2);

c_pp "extern __pid_t fork(void) __attribute__((nothrow));"
c_proto extern __pid_t fork(void);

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
  ((void)(sizeof(((r == 0) ? 1 : 0))), __c_stmt_expr({ if (r == 0) { } else __assert_fail("r == 0", "../../include/k5-thread.h", 376, __PRETTY_FUNCTION__); }));
}

c_fn static inline void k5_mutex_unlock(k5_mutex_t * m) {
  int r = k5_os_mutex_unlock(m);
  if (r != 0) {
    fprintf(stderr, "k5_mutex_unlock: Received error %d (%s)\x0a", r, strerror(r));
  }
  ((void)(sizeof(((r == 0) ? 1 : 0))), __c_stmt_expr({ if (r == 0) { } else __assert_fail("r == 0", "../../include/k5-thread.h", 388, __PRETTY_FUNCTION__); }));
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

c_typedef void * pointer;

c_struct _ss_request_entry {
  const char *const * command_names;
  void (*function)(int, const char *const *, int, void *);
  const char *const info_string;
  int flags;
};

c_typedef const struct _ss_request_entry ss_request_entry;

c_struct _ss_request_table {
  int version;
  ss_request_entry * requests;
};

c_typedef const struct _ss_request_table ss_request_table;

c_proto void ss_help(int arg0, const char *const * arg1, int arg2, void * arg3);

c_proto void ss_list_requests(int arg0, const char *const * arg1, int arg2, void * arg3);

c_proto void ss_perror(int arg0, long arg1, const char * arg2);

c_proto void ss_add_info_dir(int arg0, char * arg1, int * arg2);

c_proto void ss_delete_info_dir(int arg0, char * arg1, int * arg2);

c_struct _ss_abbrev_entry {
  char * name;
  char * * abbrev;
  unsigned int beginning_of_line : 1;
};

c_typedef struct _ss_abbrev_entry ss_abbrev_entry;

c_struct _ss_abbrev_list {
  int n_abbrevs;
  ss_abbrev_entry * first_abbrev;
};

c_typedef struct _ss_abbrev_list ss_abbrev_list;

c_typedef struct {
  ss_abbrev_list abbrevs[127];
} ss_abbrev_info;

c_struct _ss_data {
  char * subsystem_name;
  char * subsystem_version;
  int argc;
  char * * argv;
  const char * current_request;
  char * * info_dirs;
  pointer info_ptr;
  char * prompt;
  ss_request_table * * rqt_tables;
  ss_abbrev_info * abbrev_info;
  struct {
    unsigned int escape_disabled : 1;
    unsigned int abbrevs_disabled : 1;
  } flags;
  int abort;
  int exit_status;
};

c_typedef struct _ss_data ss_data;

c_proto void ss_page_stdin(void);

c_global extern ss_data * * _ss_table;

c_fn void ss_help(int argc, const char *const * argv, int sci_idx, pointer info_ptr) {
  char buffer[4096];
  const char * request_name;
  int code;
  int fd;
  int child;
  int idx;
  ss_data * info;
  request_name = (*&code = 0, (_ss_table[sci_idx])->current_request);
  if (code != 0) {
    ss_perror(sci_idx, code, "");
    return;
  }
  if (argc == 1) {
    ss_list_requests(argc, argv, sci_idx, info_ptr);
    return;
  } else
    if (argc != 2) {
      snprintf(buffer, (sizeof((buffer))), "usage:\x0a\x09%s [topic|command]\x0aor\x09%s\x0a", request_name, request_name);
      ss_perror(sci_idx, 0, buffer);
      return;
    }
  info = (_ss_table[sci_idx]);
  if (info->info_dirs == (char * *)((void *)0)) {
    ss_perror(sci_idx, (748803L), (char *)((void *)0));
    return;
  }
  if (info->info_dirs[0] == (char *)((void *)0)) {
    ss_perror(sci_idx, (748803L), (char *)((void *)0));
    return;
  }
  for (idx = 0; info->info_dirs[idx] != (char *)((void *)0); idx++) {
    (void)strncpy(buffer, info->info_dirs[idx], (sizeof((buffer))) - 1);
    buffer[(sizeof((buffer))) - 1] = '\x00';
    (void)strncat(buffer, "/", (sizeof((buffer))) - 1 - strlen(buffer));
    (void)strncat(buffer, argv[1], (sizeof((buffer))) - 1 - strlen(buffer));
    (void)strncat(buffer, ".info", (sizeof((buffer))) - 1 - strlen(buffer));
    if ((fd = open(&buffer[0], 0)) >= 0)
      goto got_it;
  }
  if ((fd = open(&buffer[0], 0)) < 0) {
    char buf[4096];
    strncpy(buf, "No info found for ", (sizeof((buf))) - 1);
    buf[(sizeof((buf))) - 1] = '\x00';
    strncat(buf, argv[1], (sizeof((buf))) - 1 - strlen(buf));
    ss_perror(sci_idx, 0, buf);
    return;
  }
  got_it:
  switch (child = fork()) {
  case -1:
    ss_perror(sci_idx, (*__errno_location()), "Can't fork for pager");
  close(fd);
  return;
  case 0:
    (void)dup2(fd, 0);
  ss_page_stdin();
  default:
    (void)close(fd);
  while (wait(((void *)0)) != child) {
  }
  ;
  }
}

c_fwd struct __dirstream;

c_typedef struct __dirstream DIR;

c_pp "extern int closedir(DIR *) __attribute__((nonnull(1)));"
c_proto extern int closedir(DIR * __dirp);

c_pp "extern DIR * opendir(const char *) __attribute__((nonnull(1), malloc));"
c_proto extern DIR * opendir(const char * __name);

c_fn void ss_add_info_dir(int sci_idx, char * info_dir, int * code_ptr) {
  ss_data * info;
  DIR * d;
  int n_dirs;
  char * * dirs;
  info = (_ss_table[sci_idx]);
  if ((info_dir == ((void *)0)) || (*info_dir == '\x00')) {
    *code_ptr = (748803L);
    return;
  }
  if ((d = opendir(info_dir)) == (DIR *)((void *)0)) {
    *code_ptr = (*__errno_location());
    return;
  }
  closedir(d);
  dirs = info->info_dirs;
  for (n_dirs = 0; dirs[n_dirs] != (char *)((void *)0); n_dirs++)
    ;
  dirs = (char * *)realloc((char *)dirs, (unsigned int)(n_dirs + 2) * (sizeof(char *)));
  if (dirs == (char * *)((void *)0)) {
    info->info_dirs = (char * *)((void *)0);
    *code_ptr = (*__errno_location());
    return;
  }
  info->info_dirs = dirs;
  dirs[n_dirs + 1] = (char *)((void *)0);
  dirs[n_dirs] = strdup(info_dir);
  *code_ptr = 0;
}

c_fn void ss_delete_info_dir(int sci_idx, char * info_dir, int * code_ptr) {
  char * * i_d;
  char * * info_dirs;
  info_dirs = (_ss_table[sci_idx])->info_dirs;
  for (i_d = info_dirs; *i_d; i_d++) {
    if (!strcmp(*i_d, info_dir)) {
      while (*i_d) {
        *i_d = *(i_d + 1);
        i_d++;
      }
      *code_ptr = 0;
      return;
    }
  }
  *code_ptr = (748803L);
}

c_tu_end sourceTU

end Krb5.UtilSs.Help
