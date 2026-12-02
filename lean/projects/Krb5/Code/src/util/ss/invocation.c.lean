import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.UtilSs.Invocation

open C99

c_tu_begin sourceTU "src/util/ss/invocation.c"


c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_proto extern _Bool __assert_single_arg(_Bool arg0);

c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern char * strerror(int) __attribute__((nothrow));"
c_proto extern char * strerror(int __errnum);

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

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

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void * calloc(size_t, size_t) __attribute__((nothrow, malloc));"
c_proto extern void * calloc(size_t __nmemb, size_t __size);

c_pp "extern void * realloc(void *, size_t) __attribute__((nothrow));"
c_proto extern void * realloc(void * __ptr, size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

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

c_pp "extern int asprintf(char **restrict, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int asprintf(char * * __ptr, const char * __fmt, ...);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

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
  ((void)(sizeof((__assert_single_arg(r == 0)))), __c_stmt_expr({ if (r == 0) { } else __assert_fail("r == 0", "../../include/k5-thread.h", 376, __PRETTY_FUNCTION__); }));
}

c_fn static inline void k5_mutex_unlock(k5_mutex_t * m) {
  int r = k5_os_mutex_unlock(m);
  if (r != 0) {
    fprintf(stderr, "k5_mutex_unlock: Received error %d (%s)\x0a", r, strerror(r));
  }
  ((void)(sizeof((__assert_single_arg(r == 0)))), __c_stmt_expr({ if (r == 0) { } else __assert_fail("r == 0", "../../include/k5-thread.h", 388, __PRETTY_FUNCTION__); }));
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

c_proto extern void initialize_ss_error_table(void);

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

c_proto int ss_create_invocation(char * arg0, char * arg1, char * arg2, ss_request_table * arg3, int * arg4);

c_proto void ss_delete_invocation(int arg0);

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

c_global extern ss_data * * _ss_table;

c_fn int ss_create_invocation(char * subsystem_name, char * version_string, char * info_ptr, ss_request_table * request_table_ptr, int * code_ptr) {
  int sci_idx;
  ss_data * new_table;
  ss_data * * table;
  ss_data * * tmp;
  *code_ptr = 0;
  table = _ss_table;
  new_table = (ss_data *)malloc((sizeof(ss_data)));
  if (new_table == ((void *)0)) {
    *code_ptr = (*__errno_location());
    return -1;
  }
  if (table == (ss_data * *)((void *)0)) {
    table = (ss_data * *)malloc(2 * (sizeof(ss_data *)));
    if (table == ((void *)0)) {
      *code_ptr = (*__errno_location());
      return -1;
    }
    table[0] = table[1] = (ss_data *)((void *)0);
    _ss_table = table;
  }
  initialize_ss_error_table();
  for (sci_idx = 1; table[sci_idx] != (ss_data *)((void *)0); sci_idx++)
    ;
  tmp = (ss_data * *)realloc((char *)table, ((unsigned int)sci_idx + 2) * (sizeof(ss_data *)));
  if (tmp == ((void *)0)) {
    *code_ptr = (*__errno_location());
    return 0;
  }
  _ss_table = table = tmp;
  table[sci_idx + 1] = (ss_data *)((void *)0);
  table[sci_idx] = ((void *)0);
  new_table->subsystem_name = subsystem_name;
  new_table->subsystem_version = version_string;
  new_table->argv = (char * *)((void *)0);
  new_table->current_request = (char *)((void *)0);
  new_table->info_dirs = (char * *)malloc((sizeof(char *)));
  if (new_table->info_dirs == ((void *)0)) {
    *code_ptr = (*__errno_location());
    free(new_table);
    return 0;
  }
  *new_table->info_dirs = (char *)((void *)0);
  new_table->info_ptr = info_ptr;
  if (asprintf(&new_table->prompt, "%s:  ", subsystem_name) < 0) {
    *code_ptr = (*__errno_location());
    free(new_table->info_dirs);
    free(new_table);
    return 0;
  }
  new_table->abbrev_info = ((void *)0);
  new_table->flags.escape_disabled = 0;
  new_table->flags.abbrevs_disabled = 0;
  new_table->rqt_tables = (ss_request_table * *)calloc(2, (sizeof(ss_request_table *)));
  if (new_table->rqt_tables == ((void *)0)) {
    *code_ptr = (*__errno_location());
    free(new_table->prompt);
    free(new_table->info_dirs);
    free(new_table);
    return 0;
  }
  *(new_table->rqt_tables) = request_table_ptr;
  *(new_table->rqt_tables + 1) = (ss_request_table *)((void *)0);
  table[sci_idx] = new_table;
  return (sci_idx);
}

c_fn void ss_delete_invocation(int sci_idx) {
  ss_data * t;
  int ignored_code;
  t = (_ss_table[sci_idx]);
  free(t->prompt);
  free(t->rqt_tables);
  while (t->info_dirs[0] != (char *)((void *)0))
    ss_delete_info_dir(sci_idx, t->info_dirs[0], &ignored_code);
  free(t->info_dirs);
  free(t);
}

c_tu_end sourceTU

end Krb5.UtilSs.Invocation
