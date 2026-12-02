import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.UtilSs.ListRqs

open C99

c_tu_begin sourceTU "src/util/ss/list_rqs.c"


c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_proto extern _Bool __assert_single_arg(_Bool arg0);

c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern char * strncpy(char *restrict, const char *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern char * strncpy(char * __dest, const char * __src, size_t __n);

c_pp "extern char * strncat(char *restrict, const char *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern char * strncat(char * __dest, const char * __src, size_t __n);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_pp "extern char * strerror(int) __attribute__((nothrow));"
c_proto extern char * strerror(int __errnum);

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef unsigned int __uid_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_typedef int __pid_t;

c_typedef long __clock_t;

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

c_typedef struct {
  unsigned long __val[16];
} __sigset_t;

c_typedef __sigset_t sigset_t;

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

c_pp "extern FILE * fdopen(int, const char *) __attribute__((nothrow, malloc));"
c_proto extern FILE * fdopen(int __fd, const char * __modes);

c_pp "extern int fprintf(FILE *restrict, const char *restrict, ...) __attribute__((nonnull(1)));"
c_proto extern int fprintf(FILE * __stream, const char * __format, ...);

c_pp "extern int fputs(const char *restrict, FILE *restrict) __attribute__((nonnull(2)));"
c_proto extern int fputs(const char * __s, FILE * __stream);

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

c_proto void ss_list_requests(int arg0, const char *const * arg1, int arg2, void * arg3);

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

c_proto int ss_pager_create(void);

c_global extern ss_data * * _ss_table;

c_union sigval {
  int sival_int;
  void * sival_ptr;
};

c_typedef union sigval __sigval_t;

c_typedef struct {
  int si_signo;
  int si_errno;
  int si_code;
  int __pad0;
  union {
    int _pad[28];
    struct {
      __pid_t si_pid;
      __uid_t si_uid;
    } _kill;
    struct {
      int si_tid;
      int si_overrun;
      __sigval_t si_sigval;
    } _timer;
    struct {
      __pid_t si_pid;
      __uid_t si_uid;
      __sigval_t si_sigval;
    } _rt;
    struct {
      __pid_t si_pid;
      __uid_t si_uid;
      int si_status;
      __clock_t si_utime;
      __clock_t si_stime;
    } _sigchld;
    struct {
      void * si_addr;
      short si_addr_lsb;
      union {
        struct {
          void * _lower;
          void * _upper;
        } _addr_bnd;
        __uint32_t _pkey;
      } _bounds;
    } _sigfault;
    struct {
      long si_band;
      int si_fd;
    } _sigpoll;
    struct {
      void * _call_addr;
      int _syscall;
      unsigned int _arch;
    } _sigsys;
  } _sifields;
} siginfo_t;

c_typedef void (*__sighandler_t)(int);

c_pp "extern int sigemptyset(sigset_t *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int sigemptyset(sigset_t * __set);

c_pp "extern int sigaddset(sigset_t *, int) __attribute__((nothrow, nonnull(1)));"
c_proto extern int sigaddset(sigset_t * __set, int __signo);

c_struct sigaction {
  union {
    __sighandler_t sa_handler;
    void (*sa_sigaction)(int, siginfo_t *, void *);
  } __sigaction_handler;
  __sigset_t sa_mask;
  int sa_flags;
  void (*sa_restorer)(void);
};

c_pp "extern int sigprocmask(int, const sigset_t *restrict, sigset_t *restrict) __attribute__((nothrow));"
c_proto extern int sigprocmask(int __how, const sigset_t * __set, sigset_t * __oset);

c_pp "extern int sigaction(int, const struct sigaction *restrict, struct sigaction *restrict) __attribute__((nothrow));"
c_proto extern int sigaction(int __sig, const struct sigaction * __act, struct sigaction * __oact);

c_proto extern __pid_t wait(int * __stat_loc);

c_global static const char twentyfive_spaces[26] = "                         ";

c_global static const char NL[2] = "\x0a";

c_fn void ss_list_requests(int argc, const char *const * argv, int sci_idx, void * info_ptr) {
  ss_request_entry * entry;
  const char *const * name;
  int spacing;
  ss_request_table * * table;
  char buffer[8192];
  FILE * output;
  int fd;
  struct sigaction nsig;
  struct sigaction osig;
  sigset_t nmask;
  sigset_t omask;
  int waitb;
  ;
  ;
  ;
  ;
  sigemptyset(&nmask);
  sigaddset(&nmask, 2);
  sigprocmask(0, &nmask, &omask);
  nsig.__sigaction_handler.sa_handler = ((__sighandler_t)1);
  sigemptyset(&nsig.sa_mask);
  nsig.sa_flags = 0;
  sigaction(2, &nsig, &osig);
  fd = ss_pager_create();
  output = fdopen(fd, "w");
  sigprocmask(2, &omask, (sigset_t *)0);
  fprintf(output, "Available %s requests:\x0a\x0a", (_ss_table[sci_idx])->subsystem_name);
  for (table = (_ss_table[sci_idx])->rqt_tables; *table; table++) {
    entry = (*table)->requests;
    for (; entry->command_names; entry++) {
      spacing = -2;
      buffer[0] = '\x00';
      if (entry->flags & 1)
        continue;
      buffer[(sizeof((buffer))) - 1] = '\x00';
      for (name = entry->command_names; *name; name++) {
        int len = strlen(*name);
        strncat(buffer, *name, (sizeof((buffer))) - 1 - strlen(buffer));
        spacing += len + 2;
        if (name[1]) {
          strncat(buffer, ", ", (sizeof((buffer))) - 1 - strlen(buffer));
        }
      }
      if (spacing > 23) {
        strncat(buffer, NL, (sizeof((buffer))) - 1 - strlen(buffer));
        fputs(buffer, output);
        spacing = 0;
        buffer[0] = '\x00';
      }
      strncat(buffer, twentyfive_spaces, (sizeof((buffer))) - 1 - (25 - spacing));
      strncpy(buffer + 25, entry->info_string, (sizeof((buffer))) - 1 - 25);
      strncat(buffer, NL, (sizeof((buffer))) - 1 - strlen(buffer));
      fputs(buffer, output);
    }
  }
  fclose(output);
  wait(&waitb);
  sigaction(2, &osig, (struct sigaction *)0);
}

c_tu_end sourceTU

end Krb5.UtilSs.ListRqs
