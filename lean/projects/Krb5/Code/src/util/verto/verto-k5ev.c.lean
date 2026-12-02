import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.UtilVerto.VertoK5ev

open C99

c_tu_begin sourceTU "src/util/verto/verto-k5ev.c"


c_typedef unsigned long size_t;

c_pp "extern int atoi(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern int atoi(const char * __nptr);

c_pp "extern long strtol(const char *restrict, char **restrict, int) __attribute__((nothrow, nonnull(1)));"
c_proto extern long strtol(const char * __nptr, char * * __endptr, int __base);

c_pp "extern long strtol(const char *restrict, char **restrict, int) __asm__(\"__isoc23_strtol\") __attribute__((nonnull(1), nothrow, nonnull(1)));"

c_pp "extern inline int atoi(const char *) __attribute__((pure, nonnull(1), gnu_inline, nothrow));"
c_pp "extern inline __attribute__((gnu_inline)) int atoi(const char * __nptr) {"
c_pp "  return (int)strtol(__nptr, (char * *)((void *)0), 10);"
c_pp "}"

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef unsigned int __uid_t;

c_typedef unsigned int __gid_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_typedef int __pid_t;

c_typedef long __clock_t;

c_typedef long __time_t;

c_typedef long __suseconds_t;

c_typedef long __ssize_t;

c_typedef long __syscall_slong_t;

c_typedef int __sig_atomic_t;

c_typedef __pid_t pid_t;

c_typedef __ssize_t ssize_t;

c_typedef __time_t time_t;

c_typedef struct {
  unsigned long __val[16];
} __sigset_t;

c_typedef __sigset_t sigset_t;

c_struct timeval {
  __time_t tv_sec;
  __suseconds_t tv_usec;
};

c_struct timespec {
  __time_t tv_sec;
  __syscall_slong_t tv_nsec;
};

c_typedef long __fd_mask;

c_typedef struct {
  __fd_mask fds_bits[16];
} fd_set;

c_typedef __fd_mask fd_mask;

c_proto extern int select(int __nfds, fd_set * __readfds, fd_set * __writefds, fd_set * __exceptfds, struct timeval * __timeout);

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void * realloc(void *, size_t) __attribute__((nothrow));"
c_proto extern void * realloc(void * __ptr, size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_pp "extern void abort(void) __attribute__((nothrow, cold, noreturn));"
c_proto extern void abort(void);

c_pp "extern char * getenv(const char *) __attribute__((nothrow, nonnull(1)));"
c_proto extern char * getenv(const char * __name);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_proto extern int nanosleep(const struct timespec * __requested_time, struct timespec * __remaining);

c_proto extern int close(int __fd);

c_proto extern ssize_t read(int __fd, void * __buf, size_t __nbytes);

c_proto extern ssize_t write(int __fd, const void * __buf, size_t __n);

c_pp "extern int pipe(int *) __attribute__((nothrow));"
c_proto extern int pipe(int * __pipedes);

c_pp "extern int dup2(int, int) __attribute__((nothrow));"
c_proto extern int dup2(int __fd, int __fd2);

c_pp "extern __pid_t getpid(void) __attribute__((nothrow));"
c_proto extern __pid_t getpid(void);

c_pp "extern __uid_t getuid(void) __attribute__((nothrow));"
c_proto extern __uid_t getuid(void);

c_pp "extern __uid_t geteuid(void) __attribute__((nothrow));"
c_proto extern __uid_t geteuid(void);

c_pp "extern __gid_t getgid(void) __attribute__((nothrow));"
c_proto extern __gid_t getgid(void);

c_pp "extern __gid_t getegid(void) __attribute__((nothrow));"
c_proto extern __gid_t getegid(void);

c_typedef pid_t verto_proc;

c_typedef int verto_proc_status;

c_fwd struct verto_ctx;

c_typedef struct verto_ctx verto_ctx;

c_fwd struct verto_ev;

c_typedef struct verto_ev verto_ev;

c_typedef enum { VERTO_EV_TYPE_NONE = 0, VERTO_EV_TYPE_IO = 1, VERTO_EV_TYPE_TIMEOUT = 1 << 1, VERTO_EV_TYPE_IDLE = 1 << 2, VERTO_EV_TYPE_SIGNAL = 1 << 3, VERTO_EV_TYPE_CHILD = 1 << 4 } verto_ev_type;

c_typedef enum { VERTO_EV_FLAG_NONE = 0, VERTO_EV_FLAG_PERSIST = 1, VERTO_EV_FLAG_PRIORITY_LOW = 1 << 1, VERTO_EV_FLAG_PRIORITY_MEDIUM = 1 << 2, VERTO_EV_FLAG_PRIORITY_HIGH = 1 << 3, VERTO_EV_FLAG_IO_READ = 1 << 4, VERTO_EV_FLAG_IO_WRITE = 1 << 5, VERTO_EV_FLAG_IO_ERROR = 1 << 7, VERTO_EV_FLAG_IO_CLOSE_FD = 1 << 8, VERTO_EV_FLAG_REINITIABLE = 1 << 6, _VERTO_EV_FLAG_MUTABLE_MASK = 62, _VERTO_EV_FLAG_MAX = 256 } verto_ev_flag;

c_proto verto_ev_type verto_get_type(const verto_ev * ev);

c_proto verto_ev_flag verto_get_flags(const verto_ev * ev);

c_proto int verto_get_fd(const verto_ev * ev);

c_proto time_t verto_get_interval(const verto_ev * ev);

c_proto int verto_get_signal(const verto_ev * ev);

c_proto verto_proc verto_get_proc(const verto_ev * ev);

c_typedef void verto_mod_ctx;

c_typedef void verto_mod_ev;

c_typedef struct {
  verto_mod_ctx * (*ctx_new)(void);
  verto_mod_ctx * (*ctx_default)(void);
  void (*ctx_free)(verto_mod_ctx *);
  void (*ctx_run)(verto_mod_ctx *);
  void (*ctx_run_once)(verto_mod_ctx *);
  void (*ctx_break)(verto_mod_ctx *);
  void (*ctx_reinitialize)(verto_mod_ctx *);
  void (*ctx_set_flags)(verto_mod_ctx *, const verto_ev *, verto_mod_ev *);
  verto_mod_ev * (*ctx_add)(verto_mod_ctx *, const verto_ev *, verto_ev_flag *);
  void (*ctx_del)(verto_mod_ctx *, const verto_ev *, verto_mod_ev *);
} verto_ctx_funcs;

c_typedef struct {
  unsigned int vers;
  const char * name;
  const char * symb;
  verto_ev_type types;
  verto_ctx_funcs * funcs;
} verto_module;

c_proto verto_ctx * verto_convert_module(const verto_module * module, int deflt, verto_mod_ctx * ctx);

c_proto void verto_fire(verto_ev * ev);

c_proto void verto_set_proc_status(verto_ev * ev, verto_proc_status status);

c_proto void verto_set_fd_state(verto_ev * ev, verto_ev_flag state);

c_proto extern int fcntl(int __fd, int __cmd, ...);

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

c_pp "extern void perror(const char *) __attribute__((cold));"
c_proto extern void perror(const char * __s);

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_proto extern _Bool __assert_single_arg(_Bool arg0);

c_typedef __sig_atomic_t sig_atomic_t;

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

c_pp "extern __sighandler_t signal(int, __sighandler_t) __attribute__((nothrow));"
c_proto extern __sighandler_t signal(int __sig, __sighandler_t __handler);

c_pp "extern int sigemptyset(sigset_t *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int sigemptyset(sigset_t * __set);

c_pp "extern int sigfillset(sigset_t *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int sigfillset(sigset_t * __set);

c_pp "extern int sigaddset(sigset_t *, int) __attribute__((nothrow, nonnull(1)));"
c_proto extern int sigaddset(sigset_t * __set, int __signo);

c_pp "extern int sigdelset(sigset_t *, int) __attribute__((nothrow, nonnull(1)));"
c_proto extern int sigdelset(sigset_t * __set, int __signo);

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

c_typedef double ev_tstamp;

c_fwd struct ev_loop;

c_enum {
  EV_UNDEF = (int)4294967295U,
  EV_NONE = 0,
  EV_READ = 1,
  EV_WRITE = 2,
  EV__IOFDSET = 128,
  EV_IO = 1,
  EV_TIMER = 256,
  EV_TIMEOUT = 256,
  EV_PERIODIC = 512,
  EV_SIGNAL = 1024,
  EV_CHILD = 2048,
  EV_STAT = 4096,
  EV_IDLE = 8192,
  EV_PREPARE = 16384,
  EV_CHECK = 32768,
  EV_EMBED = 65536,
  EV_FORK = 131072,
  EV_CLEANUP = 262144,
  EV_ASYNC = 524288,
  EV_CUSTOM = 16777216,
  EV_ERROR = (int)2147483648U
};

c_struct ev_watcher {
  int active;
  int pending;
  int priority;
  void * data;
  void (*cb)(struct ev_loop *, struct ev_watcher *, int);
};

c_typedef struct ev_watcher ev_watcher;

c_struct ev_watcher_list {
  int active;
  int pending;
  int priority;
  void * data;
  void (*cb)(struct ev_loop *, struct ev_watcher_list *, int);
  struct ev_watcher_list * next;
};

c_typedef struct ev_watcher_list ev_watcher_list;

c_struct ev_watcher_time {
  int active;
  int pending;
  int priority;
  void * data;
  void (*cb)(struct ev_loop *, struct ev_watcher_time *, int);
  ev_tstamp at;
};

c_typedef struct ev_watcher_time ev_watcher_time;

c_struct ev_io {
  int active;
  int pending;
  int priority;
  void * data;
  void (*cb)(struct ev_loop *, struct ev_io *, int);
  struct ev_watcher_list * next;
  int fd;
  int events;
};

c_typedef struct ev_io ev_io;

c_struct ev_timer {
  int active;
  int pending;
  int priority;
  void * data;
  void (*cb)(struct ev_loop *, struct ev_timer *, int);
  ev_tstamp at;
  ev_tstamp repeat;
};

c_typedef struct ev_timer ev_timer;

c_struct ev_signal {
  int active;
  int pending;
  int priority;
  void * data;
  void (*cb)(struct ev_loop *, struct ev_signal *, int);
  struct ev_watcher_list * next;
  int signum;
};

c_typedef struct ev_signal ev_signal;

c_struct ev_child {
  int active;
  int pending;
  int priority;
  void * data;
  void (*cb)(struct ev_loop *, struct ev_child *, int);
  struct ev_watcher_list * next;
  int flags;
  int pid;
  int rpid;
  int rstatus;
};

c_typedef struct ev_child ev_child;

c_struct ev_idle {
  int active;
  int pending;
  int priority;
  void * data;
  void (*cb)(struct ev_loop *, struct ev_idle *, int);
};

c_typedef struct ev_idle ev_idle;

c_struct ev_prepare {
  int active;
  int pending;
  int priority;
  void * data;
  void (*cb)(struct ev_loop *, struct ev_prepare *, int);
};

c_typedef struct ev_prepare ev_prepare;

c_struct ev_check {
  int active;
  int pending;
  int priority;
  void * data;
  void (*cb)(struct ev_loop *, struct ev_check *, int);
};

c_enum {
  EVFLAG_AUTO = 0U,
  EVFLAG_NOENV = 16777216U,
  EVFLAG_FORKCHECK = 33554432U,
  EVFLAG_NOINOTIFY = 1048576U,
  EVFLAG_NOSIGFD = 0,
  EVFLAG_SIGNALFD = 2097152U,
  EVFLAG_NOSIGMASK = 4194304U
};

c_enum {
  EVBACKEND_SELECT = 1U,
  EVBACKEND_POLL = 2U,
  EVBACKEND_EPOLL = 4U,
  EVBACKEND_KQUEUE = 8U,
  EVBACKEND_DEVPOLL = 16U,
  EVBACKEND_PORT = 32U,
  EVBACKEND_ALL = 63U,
  EVBACKEND_MASK = 65535U
};

c_proto static int k5ev_version_major(void);

c_proto static int k5ev_version_minor(void);

c_proto static unsigned int k5ev_supported_backends(void);

c_proto static unsigned int k5ev_recommended_backends(void);

c_proto static unsigned int k5ev_embeddable_backends(void);

c_proto static ev_tstamp k5ev_time(void);

c_proto static void k5ev_sleep(ev_tstamp delay);

c_proto static void k5ev_set_allocator(void * (*cb)(void *, long));

c_proto static void k5ev_set_syserr_cb(void (*cb)(const char *));

c_proto static struct ev_loop * k5ev_default_loop(unsigned int flags);

c_global static struct ev_loop * k5ev_default_loop_ptr;

c_global extern struct ev_loop * k5ev_default_loop_ptr;

c_fn static inline struct ev_loop * ev_default_loop_uc_(void) {
  return k5ev_default_loop_ptr;
}

c_fn static inline int ev_is_default_loop(struct ev_loop * loop) {
  return loop == ev_default_loop_uc_();
}

c_proto static struct ev_loop * k5ev_loop_new(unsigned int flags);

c_proto static ev_tstamp k5ev_now(struct ev_loop * loop);

c_proto static void k5ev_loop_destroy(struct ev_loop * loop);

c_proto static void k5ev_loop_fork(struct ev_loop * loop);

c_proto static unsigned int k5ev_backend(struct ev_loop * loop);

c_proto static void k5ev_now_update(struct ev_loop * loop);

c_enum { EVRUN_NOWAIT = 1, EVRUN_ONCE = 2 };

c_enum { EVBREAK_CANCEL = 0, EVBREAK_ONE = 1, EVBREAK_ALL = 2 };

c_proto static int k5ev_run(struct ev_loop * loop, int flags);

c_proto static void k5ev_break(struct ev_loop * loop, int how);

c_proto static void k5ev_ref(struct ev_loop * loop);

c_proto static void k5ev_unref(struct ev_loop * loop);

c_proto static void k5ev_once(struct ev_loop * loop, int fd, int events, ev_tstamp timeout, void (*cb)(int, void *), void * arg);

c_proto static unsigned int k5ev_iteration(struct ev_loop * loop);

c_proto static unsigned int k5ev_depth(struct ev_loop * loop);

c_proto static void k5ev_verify(struct ev_loop * loop);

c_proto static void k5ev_set_io_collect_interval(struct ev_loop * loop, ev_tstamp interval);

c_proto static void k5ev_set_timeout_collect_interval(struct ev_loop * loop, ev_tstamp interval);

c_proto static void k5ev_set_userdata(struct ev_loop * loop, void * data);

c_proto static void * k5ev_userdata(struct ev_loop * loop);

c_typedef void (*ev_loop_callback)(struct ev_loop *);

c_proto static void k5ev_set_invoke_pending_cb(struct ev_loop * loop, ev_loop_callback invoke_pending_cb);

c_proto static void k5ev_set_loop_release_cb(struct ev_loop * loop, void (*release)(struct ev_loop *), void (*acquire)(struct ev_loop *));

c_proto static unsigned int k5ev_pending_count(struct ev_loop * loop);

c_proto static void k5ev_invoke_pending(struct ev_loop * loop);

c_proto static void k5ev_suspend(struct ev_loop * loop);

c_proto static void k5ev_resume(struct ev_loop * loop);

c_proto static void k5ev_feed_event(struct ev_loop * loop, void * w, int revents);

c_proto static void k5ev_feed_fd_event(struct ev_loop * loop, int fd, int revents);

c_proto static void k5ev_feed_signal(int signum);

c_proto static void k5ev_feed_signal_event(struct ev_loop * loop, int signum);

c_proto static void k5ev_invoke(struct ev_loop * loop, void * w, int revents);

c_proto static int k5ev_clear_pending(struct ev_loop * loop, void * w);

c_proto static void k5ev_io_start(struct ev_loop * loop, ev_io * w);

c_proto static void k5ev_io_stop(struct ev_loop * loop, ev_io * w);

c_proto static void k5ev_timer_start(struct ev_loop * loop, ev_timer * w);

c_proto static void k5ev_timer_stop(struct ev_loop * loop, ev_timer * w);

c_proto static void k5ev_timer_again(struct ev_loop * loop, ev_timer * w);

c_proto static ev_tstamp k5ev_timer_remaining(struct ev_loop * loop, ev_timer * w);

c_proto static void k5ev_signal_start(struct ev_loop * loop, ev_signal * w);

c_proto static void k5ev_signal_stop(struct ev_loop * loop, ev_signal * w);

c_proto static void k5ev_child_start(struct ev_loop * loop, ev_child * w);

c_proto static void k5ev_child_stop(struct ev_loop * loop, ev_child * w);

c_proto static void k5ev_idle_start(struct ev_loop * loop, ev_idle * w);

c_proto static void k5ev_idle_stop(struct ev_loop * loop, ev_idle * w);

c_fn static inline void ev_loop(struct ev_loop * loop, int flags) {
  k5ev_run(loop, flags);
}

c_fn static inline void ev_unloop(struct ev_loop * loop, int how) {
  k5ev_break(loop, how);
}

c_fn static inline void ev_default_destroy(void) {
  k5ev_loop_destroy(k5ev_default_loop(0));
}

c_fn static inline void ev_default_fork(void) {
  k5ev_loop_fork(k5ev_default_loop(0));
}

c_fn static inline unsigned int ev_loop_count(struct ev_loop * loop) {
  return k5ev_iteration(loop);
}

c_fn static inline unsigned int ev_loop_depth(struct ev_loop * loop) {
  return k5ev_depth(loop);
}

c_fn static inline void ev_loop_verify(struct ev_loop * loop) {
  k5ev_verify(loop);
}

c_pp "extern int gettimeofday(struct timeval *restrict, void *restrict) __attribute__((nothrow, nonnull(1)));"
c_proto extern int gettimeofday(struct timeval * __tv, void * __tz);

c_proto extern __pid_t waitpid(__pid_t __pid, int * __stat_loc, int __options);

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_proto int eventfd(unsigned int initval, int flags);

c_proto int signalfd(int fd, const sigset_t * mask, int flags);

c_struct signalfd_siginfo {
  uint32_t ssi_signo;
  char pad[124];
};

c_typedef int ecb_bool;

c_pp "static inline ecb_bool ecb_is_pot32(uint32_t) __attribute__((const));"
c_proto static inline ecb_bool ecb_is_pot32(uint32_t x);

c_fn static inline ecb_bool ecb_is_pot32(uint32_t x) {
  return !(x & (x - 1));
}

c_pp "static inline ecb_bool ecb_is_pot64(uint64_t) __attribute__((const));"
c_proto static inline ecb_bool ecb_is_pot64(uint64_t x);

c_fn static inline ecb_bool ecb_is_pot64(uint64_t x) {
  return !(x & (x - 1));
}

c_pp "static inline uint8_t ecb_bitrev8(uint8_t) __attribute__((const));"
c_proto static inline uint8_t ecb_bitrev8(uint8_t x);

c_fn static inline uint8_t ecb_bitrev8(uint8_t x) {
  return ((x * 2050U & 139536U) | (x * 32800U & 558144U)) * 65793U >> 16;
}

c_pp "static inline uint16_t ecb_bitrev16(uint16_t) __attribute__((const));"
c_proto static inline uint16_t ecb_bitrev16(uint16_t x);

c_fn static inline uint16_t ecb_bitrev16(uint16_t x) {
  x = ((x >> 1) & 21845) | ((x & 21845) << 1);
  x = ((x >> 2) & 13107) | ((x & 13107) << 2);
  x = ((x >> 4) & 3855) | ((x & 3855) << 4);
  x = (x >> 8) | (x << 8);
  return x;
}

c_pp "static inline uint32_t ecb_bitrev32(uint32_t) __attribute__((const));"
c_proto static inline uint32_t ecb_bitrev32(uint32_t x);

c_fn static inline uint32_t ecb_bitrev32(uint32_t x) {
  x = ((x >> 1) & 1431655765) | ((x & 1431655765) << 1);
  x = ((x >> 2) & 858993459) | ((x & 858993459) << 2);
  x = ((x >> 4) & 252645135) | ((x & 252645135) << 4);
  x = ((x >> 8) & 16711935) | ((x & 16711935) << 8);
  x = (x >> 16) | (x << 16);
  return x;
}

c_pp "static inline int ecb_popcount64(uint64_t) __attribute__((const));"
c_proto static inline int ecb_popcount64(uint64_t x);

c_fn static inline int ecb_popcount64(uint64_t x) {
  return __builtin_popcount(x) + __builtin_popcount(x >> 32);
}

c_pp "static inline uint8_t ecb_rotl8(uint8_t, unsigned int) __attribute__((const));"
c_proto static inline uint8_t ecb_rotl8(uint8_t x, unsigned int count);

c_pp "static inline uint8_t ecb_rotr8(uint8_t, unsigned int) __attribute__((const));"
c_proto static inline uint8_t ecb_rotr8(uint8_t x, unsigned int count);

c_pp "static inline uint16_t ecb_rotl16(uint16_t, unsigned int) __attribute__((const));"
c_proto static inline uint16_t ecb_rotl16(uint16_t x, unsigned int count);

c_pp "static inline uint16_t ecb_rotr16(uint16_t, unsigned int) __attribute__((const));"
c_proto static inline uint16_t ecb_rotr16(uint16_t x, unsigned int count);

c_pp "static inline uint32_t ecb_rotl32(uint32_t, unsigned int) __attribute__((const));"
c_proto static inline uint32_t ecb_rotl32(uint32_t x, unsigned int count);

c_pp "static inline uint32_t ecb_rotr32(uint32_t, unsigned int) __attribute__((const));"
c_proto static inline uint32_t ecb_rotr32(uint32_t x, unsigned int count);

c_pp "static inline uint64_t ecb_rotl64(uint64_t, unsigned int) __attribute__((const));"
c_proto static inline uint64_t ecb_rotl64(uint64_t x, unsigned int count);

c_pp "static inline uint64_t ecb_rotr64(uint64_t, unsigned int) __attribute__((const));"
c_proto static inline uint64_t ecb_rotr64(uint64_t x, unsigned int count);

c_fn static inline uint8_t ecb_rotl8(uint8_t x, unsigned int count) {
  return (x >> (8 - count)) | (x << count);
}

c_fn static inline uint8_t ecb_rotr8(uint8_t x, unsigned int count) {
  return (x << (8 - count)) | (x >> count);
}

c_fn static inline uint16_t ecb_rotl16(uint16_t x, unsigned int count) {
  return (x >> (16 - count)) | (x << count);
}

c_fn static inline uint16_t ecb_rotr16(uint16_t x, unsigned int count) {
  return (x << (16 - count)) | (x >> count);
}

c_fn static inline uint32_t ecb_rotl32(uint32_t x, unsigned int count) {
  return (x >> (32 - count)) | (x << count);
}

c_fn static inline uint32_t ecb_rotr32(uint32_t x, unsigned int count) {
  return (x << (32 - count)) | (x >> count);
}

c_fn static inline uint64_t ecb_rotl64(uint64_t x, unsigned int count) {
  return (x >> (64 - count)) | (x << count);
}

c_fn static inline uint64_t ecb_rotr64(uint64_t x, unsigned int count) {
  return (x << (64 - count)) | (x >> count);
}

c_pp "static inline uint32_t ecb_byteorder_helper(void) __attribute__((const));"
c_proto static inline uint32_t ecb_byteorder_helper(void);

c_fn static inline uint32_t ecb_byteorder_helper(void) {
  return 1144201745;
}

c_pp "static inline ecb_bool ecb_big_endian(void) __attribute__((const));"
c_proto static inline ecb_bool ecb_big_endian(void);

c_fn static inline ecb_bool ecb_big_endian(void) {
  return ecb_byteorder_helper() == 287454020;
}

c_pp "static inline ecb_bool ecb_little_endian(void) __attribute__((const));"
c_proto static inline ecb_bool ecb_little_endian(void);

c_fn static inline ecb_bool ecb_little_endian(void) {
  return ecb_byteorder_helper() == 1144201745;
}

c_pp "static inline uint32_t ecb_binary16_to_binary32(uint32_t) __attribute__((const));"
c_proto static inline uint32_t ecb_binary16_to_binary32(uint32_t x);

c_fn static inline uint32_t ecb_binary16_to_binary32(uint32_t x) {
  unsigned int s = (x & 32768) << (31 - 15);
  int e = (x >> 10) & 31;
  unsigned int m = x & 1023;
  if (__builtin_expect((!!(e == 31)), (0)))
    e = 255 - (127 - 15);
  else
    if (__builtin_expect((!!(!e)), (0))) {
      if (__builtin_expect((!!(!m)), (1)))
        e = 0 - (127 - 15);
      else {
        unsigned int s = 10 - (__builtin_clz(m) ^ 31);
        m = (m << s) & 1023;
        e -= s - 1;
      }
    }
  e += 127 - 15;
  return s | (e << 23) | (m << (23 - 10));
}

c_pp "static inline uint16_t ecb_binary32_to_binary16(uint32_t) __attribute__((const));"
c_proto static inline uint16_t ecb_binary32_to_binary16(uint32_t x);

c_fn static inline uint16_t ecb_binary32_to_binary16(uint32_t x) {
  unsigned int s = (x >> 16) & 32768;
  unsigned int e = ((x >> 23) & 255) - (127 - 15);
  unsigned int m = x & 8388607;
  x &= 2147483647;
  if (__builtin_expect((!!(947912704 <= x && x <= 1199566847)), (1))) {
    m += 4095 + ((m >> (23 - 10)) & 1);
    if (__builtin_expect((!!(m >= 8388608)), (0))) {
      m >>= 1;
      e += 1;
    }
    return s | (e << 10) | (m >> (23 - 10));
  }
  if (__builtin_expect((!!(1199566847 < x && x <= 2139095040)), (1)))
    return s | 31744;
  if (__builtin_expect((!!(x < 947912704)), (1))) {
    if (__builtin_expect((!!(!x)), (1)))
      return s;
    if (e < (14 - 24))
      return s;
    m |= 8388608;
    {
      unsigned int bits = 14 - e;
      unsigned int half = (1 << (bits - 1)) - 1;
      unsigned int even = (m >> bits) & 1;
      m = (m + half + even) >> bits;
    }
    return s | m;
  }
  m >>= 13;
  return s | 31744 | m | !m;
}

c_pp "static inline uint32_t ecb_float_to_binary32(float) __attribute__((const));"
c_proto static inline uint32_t ecb_float_to_binary32(float x);

c_fn static inline uint32_t ecb_float_to_binary32(float x) {
  uint32_t r;
  memcpy(&r, &x, 4);
  return r;
}

c_pp "static inline float ecb_binary32_to_float(uint32_t) __attribute__((const));"
c_proto static inline float ecb_binary32_to_float(uint32_t x);

c_fn static inline float ecb_binary32_to_float(uint32_t x) {
  float r;
  memcpy(&r, &x, 4);
  return r;
}

c_pp "static inline uint64_t ecb_double_to_binary64(double) __attribute__((const));"
c_proto static inline uint64_t ecb_double_to_binary64(double x);

c_fn static inline uint64_t ecb_double_to_binary64(double x) {
  uint64_t r;
  memcpy(&r, &x, 8);
  return r;
}

c_pp "static inline double ecb_binary64_to_double(uint64_t) __attribute__((const));"
c_proto static inline double ecb_binary64_to_double(uint64_t x);

c_fn static inline double ecb_binary64_to_double(uint64_t x) {
  double r;
  memcpy(&r, &x, 8);
  return r;
}

c_pp "static inline uint16_t ecb_float_to_binary16(float) __attribute__((const));"
c_proto static inline uint16_t ecb_float_to_binary16(float x);

c_fn static inline uint16_t ecb_float_to_binary16(float x) {
  return ecb_binary32_to_binary16(ecb_float_to_binary32(x));
}

c_pp "static inline float ecb_binary16_to_float(uint16_t) __attribute__((const));"
c_proto static inline float ecb_binary16_to_float(uint16_t x);

c_fn static inline float ecb_binary16_to_float(uint16_t x) {
  return ecb_binary32_to_float(ecb_binary16_to_binary32(x));
}

c_typedef ev_watcher * W;

c_typedef ev_watcher_list * WL;

c_typedef ev_watcher_time * WT;

c_pp "static ev_tstamp ev_floor(ev_tstamp) __attribute__((noinline));"
c_fn static ev_tstamp ev_floor(ev_tstamp v) {
  const ev_tstamp shift = (sizeof(unsigned long)) >= 8 ? __c_flt "1.8446744073709552E+19" : __c_flt "4294967296.0";
  if (__builtin_expect((!!(v >= shift)), (0))) {
    ev_tstamp f;
    if (v == v - __c_flt "1.0")
      return v;
    f = shift * ev_floor(v * (__c_flt "1.0" / shift));
    return f + ev_floor(v - f);
  }
  if (__builtin_expect((!!(v < __c_flt "0.0")), (0))) {
    ev_tstamp f = -ev_floor(-v);
    return f - (f == v ? 0 : 1);
  }
  return (unsigned long)v;
}

c_struct utsname {
  char sysname[65];
  char nodename[65];
  char release[65];
  char version[65];
  char machine[65];
  char domainname[65];
};

c_pp "extern int uname(struct utsname *) __attribute__((nothrow));"
c_proto extern int uname(struct utsname * __name);

c_pp "static unsigned int ev_linux_version(void) __attribute__((noinline));"
c_fn static unsigned int ev_linux_version(void) {
  unsigned int v = 0;
  struct utsname buf;
  int i;
  char * p = buf.release;
  if (uname(&buf))
    return 0;
  for (i = 3 + 1; .-i; ) {
    unsigned int c = 0;
    for (; ; ) {
      if (*p >= '0' && *p <= '9')
        c = c * 10 + *p++ - '0';
      else {
        p += *p == '.';
        break;
      }
    }
    v = (v << 8) | c;
  }
  return v;
}

c_global static void (*syserr_cb)(const char *);

c_fn static void k5ev_set_syserr_cb(void (*cb)(const char *)) {
  syserr_cb = cb;
}

c_pp "static void ev_syserr(const char *) __attribute__((noinline));"
c_fn static void ev_syserr(const char * msg) {
  if (!msg)
    msg = "(libev) system error";
  if (syserr_cb)
    syserr_cb(msg);
  else {
    perror(msg);
    abort();
  }
}

c_fn static void * ev_realloc_emul(void * ptr, long size) {
  if (size)
    return realloc(ptr, size);
  free(ptr);
  return 0;
}

c_global static void * (*alloc)(void *, long) = ev_realloc_emul;

c_fn static void k5ev_set_allocator(void * (*cb)(void *, long)) {
  alloc = cb;
}

c_fn static inline void * ev_realloc(void * ptr, long size) {
  ptr = alloc(ptr, size);
  if (!ptr && size) {
    fprintf(stderr, "(libev) cannot allocate %ld bytes, aborting.", size);
    abort();
  }
  return ptr;
}

c_typedef struct {
  WL head;
  unsigned char events;
  unsigned char reify;
  unsigned char emask;
  unsigned char unused;
} ANFD;

c_typedef struct {
  W w;
  int events;
} ANPENDING;

c_typedef struct {
  ev_tstamp at;
  WT w;
} ANHE;

c_fwd struct pollfd;

c_struct ev_loop {
  ev_tstamp ev_rt_now;
  ev_tstamp now_floor;
  ev_tstamp mn_now;
  ev_tstamp rtmn_diff;
  W * rfeeds;
  int rfeedmax;
  int rfeedcnt;
  ANPENDING * pendings[5];
  int pendingmax[5];
  int pendingcnt[5];
  int pendingpri;
  ev_prepare pending_w;
  ev_tstamp io_blocktime;
  ev_tstamp timeout_blocktime;
  int backend;
  int activecnt;
  volatile sig_atomic_t loop_done;
  int backend_fd;
  ev_tstamp backend_mintime;
  void (*backend_modify)(struct ev_loop *, int, int, int);
  void (*backend_poll)(struct ev_loop *, ev_tstamp);
  ANFD * anfds;
  int anfdmax;
  int evpipe[2];
  ev_io pipe_w;
  volatile sig_atomic_t pipe_write_wanted;
  volatile sig_atomic_t pipe_write_skipped;
  pid_t curpid;
  char postfork;
  void * vec_ri;
  void * vec_ro;
  void * vec_wi;
  void * vec_wo;
  int vec_max;
  struct pollfd * polls;
  int pollmax;
  int pollcnt;
  int * pollidxs;
  int pollidxmax;
  int * fdchanges;
  int fdchangemax;
  int fdchangecnt;
  ANHE * timers;
  int timermax;
  int timercnt;
  ev_idle * * idles[5];
  int idlemax[5];
  int idlecnt[5];
  int idleall;
  struct ev_prepare * * prepares;
  int preparemax;
  int preparecnt;
  struct ev_check * * checks;
  int checkmax;
  int checkcnt;
  volatile sig_atomic_t sig_pending;
  int sigfd;
  ev_io sigfd_w;
  sigset_t sigfd_set;
  unsigned int origflags;
  unsigned int loop_count;
  unsigned int loop_depth;
  void * userdata;
  void (*release_cb)(struct ev_loop *);
  void (*acquire_cb)(struct ev_loop *);
  ev_loop_callback invoke_cb;
};

c_global static struct ev_loop default_loop_struct;

c_global static struct ev_loop * k5ev_default_loop_ptr = 0;

c_fn static ev_tstamp k5ev_time(void) {
  struct timeval tv;
  gettimeofday(&tv, 0);
  return tv.tv_sec + tv.tv_usec * __c_flt "9.9999999999999995E-7";
}

c_fn static inline ev_tstamp get_clock(void) {
  return k5ev_time();
}

c_fn static ev_tstamp k5ev_now(struct ev_loop * loop) {
  return ((loop)->ev_rt_now);
}

c_fn static void k5ev_sleep(ev_tstamp delay) {
  if (delay > __c_flt "0.0") {
    struct timespec ts;
    do {
      ts.tv_sec = (long)delay;
      ts.tv_nsec = (long)((delay - ts.tv_sec) * __c_flt "1.0E+9");
    } while (0);
    nanosleep(&ts, 0);
  }
}

c_fn static inline int array_nextsize(int elem, int cur, int cnt) {
  int ncur = cur + 1;
  do
    ncur <<= 1;
  while (cnt > ncur);
  if (elem * ncur > 4096 - (sizeof(void *)) * 4) {
    ncur *= elem;
    ncur = (ncur + elem + (4096 - 1) + (sizeof(void *)) * 4) & ~(4096 - 1);
    ncur = ncur - (sizeof(void *)) * 4;
    ncur /= elem;
  }
  return ncur;
}

c_pp "static void * array_realloc(int, void *, int *, int) __attribute__((noinline));"
c_fn static void * array_realloc(int elem, void * base, int * cur, int cnt) {
  *cur = array_nextsize(elem, *cur, cnt);
  return ev_realloc(base, elem * *cur);
}

c_pp "static void pendingcb(struct ev_loop *, ev_prepare *, int) __attribute__((noinline));"
c_fn static void pendingcb(struct ev_loop * loop, ev_prepare * w, int revents) {
}

c_pp "static void k5ev_feed_event(struct ev_loop *, void *, int) __attribute__((noinline));"
c_fn static void k5ev_feed_event(struct ev_loop * loop, void * w, int revents) {
  W w_ = (W)w;
  int pri = (((W)w_)->priority - (((79) & 4) ? -2 : 0));
  if (__builtin_expect((!!(w_->pending)), (0)))
    ((loop)->pendings)[pri][w_->pending - 1].events |= revents;
  else {
    w_->pending = ++((loop)->pendingcnt)[pri];
    if (__builtin_expect((!!((w_->pending) > (((loop)->pendingmax)[pri]))), (0))) {
      int ocur_ = (((loop)->pendingmax)[pri]);
      (((loop)->pendings)[pri]) = (ANPENDING *)array_realloc((sizeof(ANPENDING)), (((loop)->pendings)[pri]), &(((loop)->pendingmax)[pri]), (w_->pending));
      ;
    }
    ;
    ((loop)->pendings)[pri][w_->pending - 1].w = w_;
    ((loop)->pendings)[pri][w_->pending - 1].events = revents;
  }
  ((loop)->pendingpri) = ((((79) & 4) ? +2 : 0) - (((79) & 4) ? -2 : 0) + 1) - 1;
}

c_fn static inline void feed_reverse(struct ev_loop * loop, W w) {
  if (__builtin_expect((!!((((loop)->rfeedcnt) + 1) > (((loop)->rfeedmax)))), (0))) {
    int ocur_ = (((loop)->rfeedmax));
    (((loop)->rfeeds)) = (W *)array_realloc((sizeof(W)), (((loop)->rfeeds)), &(((loop)->rfeedmax)), (((loop)->rfeedcnt) + 1));
    ;
  }
  ;
  ((loop)->rfeeds)[((loop)->rfeedcnt)++] = w;
}

c_fn static inline void feed_reverse_done(struct ev_loop * loop, int revents) {
  do
    k5ev_feed_event(loop, ((loop)->rfeeds)[.-((loop)->rfeedcnt)], revents);
  while (((loop)->rfeedcnt));
}

c_fn static inline void queue_events(struct ev_loop * loop, W * events, int eventcnt, int type) {
  int i;
  for (i = 0; i < eventcnt; ++i)
    k5ev_feed_event(loop, events[i], type);
}

c_fn static inline void fd_event_nocheck(struct ev_loop * loop, int fd, int revents) {
  ANFD * anfd = ((loop)->anfds) + fd;
  ev_io * w;
  for (w = (ev_io *)anfd->head; w; w = (ev_io *)((WL)w)->next) {
    int ev = w->events & revents;
    if (ev)
      k5ev_feed_event(loop, (W)w, ev);
  }
}

c_fn static inline void fd_event(struct ev_loop * loop, int fd, int revents) {
  ANFD * anfd = ((loop)->anfds) + fd;
  if (__builtin_expect((!!(!anfd->reify)), (1)))
    fd_event_nocheck(loop, fd, revents);
}

c_fn static void k5ev_feed_fd_event(struct ev_loop * loop, int fd, int revents) {
  if (fd >= 0 && fd < ((loop)->anfdmax))
    fd_event_nocheck(loop, fd, revents);
}

c_fn static inline void fd_reify(struct ev_loop * loop) {
  int i;
  for (i = 0; i < ((loop)->fdchangecnt); ++i) {
    int fd = ((loop)->fdchanges)[i];
    ANFD * anfd = ((loop)->anfds) + fd;
    ev_io * w;
    unsigned char o_events = anfd->events;
    unsigned char o_reify = anfd->reify;
    anfd->reify = 0;
    {
      anfd->events = 0;
      for (w = (ev_io *)anfd->head; w; w = (ev_io *)((WL)w)->next)
        anfd->events |= (unsigned char)w->events;
      if (o_events != anfd->events)
        o_reify = EV__IOFDSET;
    }
    if (o_reify & EV__IOFDSET)
      ((loop)->backend_modify)(loop, fd, o_events, anfd->events);
  }
  ((loop)->fdchangecnt) = 0;
}

c_fn static inline void fd_change(struct ev_loop * loop, int fd, int flags) {
  unsigned char reify = ((loop)->anfds)[fd].reify;
  ((loop)->anfds)[fd].reify |= flags;
  if (__builtin_expect((!!(!reify)), (1))) {
    ++((loop)->fdchangecnt);
    if (__builtin_expect((!!((((loop)->fdchangecnt)) > (((loop)->fdchangemax)))), (0))) {
      int ocur_ = (((loop)->fdchangemax));
      (((loop)->fdchanges)) = (int *)array_realloc((sizeof(int)), (((loop)->fdchanges)), &(((loop)->fdchangemax)), (((loop)->fdchangecnt)));
      ;
    }
    ;
    ((loop)->fdchanges)[((loop)->fdchangecnt) - 1] = fd;
  }
}

c_fn static inline void fd_kill(struct ev_loop * loop, int fd) {
  ev_io * w;
  while ((w = (ev_io *)((loop)->anfds)[fd].head)) {
    k5ev_io_stop(loop, w);
    k5ev_feed_event(loop, (W)w, EV_ERROR | EV_READ | EV_WRITE);
  }
}

c_fn static inline int fd_valid(int fd) {
  return fcntl(fd, 1) != -1;
}

c_pp "static void fd_ebadf(struct ev_loop *) __attribute__((noinline));"
c_fn static void fd_ebadf(struct ev_loop * loop) {
  int fd;
  for (fd = 0; fd < ((loop)->anfdmax); ++fd)
    if (((loop)->anfds)[fd].events)
      if (!fd_valid(fd) && (*__errno_location()) == 9)
        fd_kill(loop, fd);
}

c_pp "static void fd_enomem(struct ev_loop *) __attribute__((noinline));"
c_fn static void fd_enomem(struct ev_loop * loop) {
  int fd;
  for (fd = ((loop)->anfdmax); fd.-; )
    if (((loop)->anfds)[fd].events) {
      fd_kill(loop, fd);
      break;
    }
}

c_pp "static void fd_rearm_all(struct ev_loop *) __attribute__((noinline));"
c_fn static void fd_rearm_all(struct ev_loop * loop) {
  int fd;
  for (fd = 0; fd < ((loop)->anfdmax); ++fd)
    if (((loop)->anfds)[fd].events) {
      ((loop)->anfds)[fd].events = 0;
      ((loop)->anfds)[fd].emask = 0;
      fd_change(loop, fd, EV__IOFDSET | 1);
    }
}

c_fn static inline void fd_intern(int fd) {
  fcntl(fd, 2, 1);
  fcntl(fd, 4, 2048);
}

c_fn static inline void downheap(ANHE * heap, int N, int k) {
  ANHE he = heap[k];
  ANHE * E = heap + N + (4 - 1);
  for (; ; ) {
    ev_tstamp minat;
    ANHE * minpos;
    ANHE * pos = heap + 4 * (k - (4 - 1)) + (4 - 1) + 1;
    if (__builtin_expect((!!(pos + 4 - 1 < E)), (1))) {
      (minpos = pos + 0), (minat = (*minpos).at);
      if ((pos[1]).at < minat)
        (minpos = pos + 1), (minat = (*minpos).at);
      if ((pos[2]).at < minat)
        (minpos = pos + 2), (minat = (*minpos).at);
      if ((pos[3]).at < minat)
        (minpos = pos + 3), (minat = (*minpos).at);
    } else
      if (pos < E) {
        (minpos = pos + 0), (minat = (*minpos).at);
        if (pos + 1 < E && (pos[1]).at < minat)
          (minpos = pos + 1), (minat = (*minpos).at);
        if (pos + 2 < E && (pos[2]).at < minat)
          (minpos = pos + 2), (minat = (*minpos).at);
        if (pos + 3 < E && (pos[3]).at < minat)
          (minpos = pos + 3), (minat = (*minpos).at);
      } else
        break;
    if ((he).at <= minat)
      break;
    heap[k] = *minpos;
    ((W)((*minpos).w))->active = k;
    k = minpos - heap;
  }
  heap[k] = he;
  ((W)((he).w))->active = k;
}

c_fn static inline void upheap(ANHE * heap, int k) {
  ANHE he = heap[k];
  for (; ; ) {
    int p = ((((k) - (4 - 1) - 1) / 4) + (4 - 1));
    if (((p) == (k)) || (heap[p]).at <= (he).at)
      break;
    heap[k] = heap[p];
    ((W)((heap[k]).w))->active = k;
    k = p;
  }
  heap[k] = he;
  ((W)((he).w))->active = k;
}

c_fn static inline void adjustheap(ANHE * heap, int N, int k) {
  if (k > (4 - 1) && (heap[k]).at <= (heap[((((k) - (4 - 1) - 1) / 4) + (4 - 1))]).at)
    upheap(heap, k);
  else
    downheap(heap, N, k);
}

c_fn static inline void reheap(ANHE * heap, int N) {
  int i;
  for (i = 0; i < N; ++i)
    upheap(heap, i + (4 - 1));
}

c_typedef struct {
  volatile sig_atomic_t pending;
  struct ev_loop * loop;
  WL head;
} ANSIG;

c_global static ANSIG signals[64];

c_pp "static void evpipe_init(struct ev_loop *) __attribute__((noinline));"
c_fn static void evpipe_init(struct ev_loop * loop) {
  if (!(0 + ((ev_watcher *)(void *)(&((loop)->pipe_w)))->active)) {
    int fds[2];
    fds[0] = -1;
    fds[1] = eventfd(0, 2048 | 524288);
    if (fds[1] < 0 && (*__errno_location()) == 22)
      fds[1] = eventfd(0, 0);
    if (fds[1] < 0) {
      while (pipe(fds))
        ev_syserr("(libev) error creating signal/async pipe");
      fd_intern(fds[0]);
    }
    ((loop)->evpipe)[0] = fds[0];
    if (((loop)->evpipe)[1] < 0)
      ((loop)->evpipe)[1] = fds[1];
    else {
      dup2(fds[1], ((loop)->evpipe)[1]);
      close(fds[1]);
    }
    fd_intern(((loop)->evpipe)[1]);
    do {
      (&((loop)->pipe_w))->fd = (((loop)->evpipe)[0] < 0 ? ((loop)->evpipe)[1] : ((loop)->evpipe)[0]);
      (&((loop)->pipe_w))->events = (EV_READ) | EV__IOFDSET;
    } while (0);
    k5ev_io_start(loop, &((loop)->pipe_w));
    k5ev_unref(loop);
  }
}

c_fn static inline void evpipe_write(struct ev_loop * loop, volatile sig_atomic_t * flag) {
  __asm__("mfence" :  :  : "memory");
  if (__builtin_expect((!!(*flag)), (1)))
    return;
  *flag = 1;
  __asm__("" :  : );
  ((loop)->pipe_write_skipped) = 1;
  __asm__("mfence" :  :  : "memory");
  if (((loop)->pipe_write_wanted)) {
    int old_errno;
    ((loop)->pipe_write_skipped) = 0;
    __asm__("" :  : );
    old_errno = (*__errno_location());
    if (((loop)->evpipe)[0] < 0) {
      uint64_t counter = 1;
      write(((loop)->evpipe)[1], &counter, (sizeof(uint64_t)));
    } else {
      write(((loop)->evpipe)[1], &(((loop)->evpipe)[1]), 1);
    }
    (*__errno_location()) = old_errno;
  }
}

c_fn static void pipecb(struct ev_loop * loop, ev_io * iow, int revents) {
  int i;
  if (revents & EV_READ) {
    if (((loop)->evpipe)[0] < 0) {
      uint64_t counter;
      read(((loop)->evpipe)[1], &counter, (sizeof(uint64_t)));
    } else {
      char dummy[4];
      read(((loop)->evpipe)[0], &dummy, (sizeof((dummy))));
    }
  }
  ((loop)->pipe_write_skipped) = 0;
  __asm__("mfence" :  :  : "memory");
  if (((loop)->sig_pending)) {
    ((loop)->sig_pending) = 0;
    __asm__("mfence" :  :  : "memory");
    for (i = ((64 + 1)) - 1; i.-; )
      if (__builtin_expect((!!(signals[i].pending)), (0)))
        k5ev_feed_signal_event(loop, i + 1);
  }
}

c_fn static void k5ev_feed_signal(int signum) {
  struct ev_loop * loop;
  __asm__("" :  :  : "memory");
  loop = signals[signum - 1].loop;
  if (!loop)
    return;
  signals[signum - 1].pending = 1;
  evpipe_write(loop, &((loop)->sig_pending));
}

c_fn static void ev_sighandler(int signum) {
  k5ev_feed_signal(signum);
}

c_pp "static void k5ev_feed_signal_event(struct ev_loop *, int) __attribute__((noinline));"
c_fn static void k5ev_feed_signal_event(struct ev_loop * loop, int signum) {
  WL w;
  if (__builtin_expect((!!(signum <= 0 || signum >= ((64 + 1)))), (0)))
    return;
  .-signum;
  if (__builtin_expect((!!(signals[signum].loop != loop)), (0)))
    return;
  signals[signum].pending = 0;
  __asm__("" :  : );
  for (w = signals[signum].head; w; w = w->next)
    k5ev_feed_event(loop, (W)w, EV_SIGNAL);
}

c_fn static void sigfdcb(struct ev_loop * loop, ev_io * iow, int revents) {
  struct signalfd_siginfo si[2];
  struct signalfd_siginfo * sip;
  for (; ; ) {
    ssize_t res = read(((loop)->sigfd), si, (sizeof((si))));
    for (sip = si; (char *)sip < (char *)si + res; ++sip)
      k5ev_feed_signal_event(loop, sip->ssi_signo);
    if (res < (ssize_t)(sizeof((si))))
      break;
  }
}

c_global static WL childs[16];

c_global static ev_signal childev;

c_fn static inline void child_reap(struct ev_loop * loop, int chain, int pid, int status) {
  ev_child * w;
  int traced = (((status) & 255) == 127) || ((status) == 65535);
  for (w = (ev_child *)childs[chain & ((((79) & 2) ? 16 : 1) - 1)]; w; w = (ev_child *)((WL)w)->next) {
    if ((w->pid == pid || !w->pid) && (!traced || (w->flags & 1))) {
      ((ev_watcher *)(void *)(w))->priority = ((((79) & 4) ? +2 : 0));
      w->rpid = pid;
      w->rstatus = status;
      k5ev_feed_event(loop, (W)w, EV_CHILD);
    }
  }
}

c_fn static void childcb(struct ev_loop * loop, ev_signal * sw, int revents) {
  int pid;
  int status;
  if (0 >= (pid = waitpid(-1, &status, 1 | 2 | 8)))
    if (!8 || (*__errno_location()) != 22 || 0 >= (pid = waitpid(-1, &status, 1 | 2)))
      return;
  k5ev_feed_event(loop, (W)sw, EV_SIGNAL);
  child_reap(loop, pid, pid, status);
  if ((((79) & 2) ? 16 : 1) > 1)
    child_reap(loop, 0, pid, status);
}

c_typedef unsigned long nfds_t;

c_struct pollfd {
  int fd;
  short events;
  short revents;
};

c_proto extern int poll(struct pollfd * __fds, nfds_t __nfds, int __timeout);

c_fn static inline void pollidx_init(int * base, int count) {
  while (count.-)
    *base++ = -1;
}

c_fn static void poll_modify(struct ev_loop * loop, int fd, int oev, int nev) {
  int idx;
  if (oev == nev)
    return;
  if (__builtin_expect((!!((fd + 1) > (((loop)->pollidxmax)))), (0))) {
    int ocur_ = (((loop)->pollidxmax));
    (((loop)->pollidxs)) = (int *)array_realloc((sizeof(int)), (((loop)->pollidxs)), &(((loop)->pollidxmax)), (fd + 1));
    pollidx_init((((loop)->pollidxs)) + (ocur_), (((loop)->pollidxmax)) - ocur_);
  }
  ;
  idx = ((loop)->pollidxs)[fd];
  if (idx < 0) {
    ((loop)->pollidxs)[fd] = idx = ((loop)->pollcnt)++;
    if (__builtin_expect((!!((((loop)->pollcnt)) > (((loop)->pollmax)))), (0))) {
      int ocur_ = (((loop)->pollmax));
      (((loop)->polls)) = (struct pollfd *)array_realloc((sizeof(struct pollfd)), (((loop)->polls)), &(((loop)->pollmax)), (((loop)->pollcnt)));
      ;
    }
    ;
    ((loop)->polls)[idx].fd = fd;
  }
  ((void)(sizeof((__assert_single_arg(((loop)->polls)[idx].fd == fd)))), __c_stmt_expr({ if (((loop)->polls)[idx].fd == fd) { } else __assert_fail("polls [idx].fd == fd", "./ev_poll.c", 70, __PRETTY_FUNCTION__); }));
  if (nev)
    ((loop)->polls)[idx].events = (nev & EV_READ ? 1 : 0) | (nev & EV_WRITE ? 4 : 0);
  else {
    ((loop)->pollidxs)[fd] = -1;
    if (__builtin_expect((!!(idx < .-((loop)->pollcnt))), (1))) {
      ((loop)->polls)[idx] = ((loop)->polls)[((loop)->pollcnt)];
      ((loop)->pollidxs)[((loop)->polls)[idx].fd] = idx;
    }
  }
}

c_fn static void poll_poll(struct ev_loop * loop, ev_tstamp timeout) {
  struct pollfd * p;
  int res;
  if (__builtin_expect((!!(((loop)->release_cb))), (0)))
    ((loop)->release_cb)(loop);
  res = poll(((loop)->polls), ((loop)->pollcnt), timeout * __c_flt "1000.0");
  if (__builtin_expect((!!(((loop)->acquire_cb))), (0)))
    ((loop)->acquire_cb)(loop);
  if (__builtin_expect((!!(res < 0)), (0))) {
    if ((*__errno_location()) == 9)
      fd_ebadf(loop);
    else
      if ((*__errno_location()) == 12 && !syserr_cb)
        fd_enomem(loop);
      else
        if ((*__errno_location()) != 4)
          ev_syserr("(libev) poll");
  } else
    for (p = ((loop)->polls); res; ++p) {
      ((void)(sizeof((__assert_single_arg(("libev: poll() returned illegal result, broken BSD kernel?", p < ((loop)->polls) + ((loop)->pollcnt)))))), __c_stmt_expr({ if (("libev: poll() returned illegal result, broken BSD kernel?", p < ((loop)->polls) + ((loop)->pollcnt))) { } else __assert_fail("(\"libev: poll() returned illegal result, broken BSD kernel?\", p < polls + pollcnt)", "./ev_poll.c", 110, __PRETTY_FUNCTION__); }));
      if (__builtin_expect((!!(p->revents)), (0))) {
        .-res;
        if (__builtin_expect((!!(p->revents & 32)), (0)))
          fd_kill(loop, p->fd);
        else
          fd_event(loop, p->fd, (p->revents & (4 | 8 | 16) ? EV_WRITE : 0) | (p->revents & (1 | 8 | 16) ? EV_READ : 0));
      }
    }
}

c_fn static inline int poll_init(struct ev_loop * loop, int flags) {
  ((loop)->backend_mintime) = __c_flt "0.001";
  ((loop)->backend_modify) = poll_modify;
  ((loop)->backend_poll) = poll_poll;
  ((loop)->pollidxs) = 0;
  ((loop)->pollidxmax) = 0;
  ((loop)->polls) = 0;
  ((loop)->pollmax) = 0;
  ((loop)->pollcnt) = 0;
  return EVBACKEND_POLL;
}

c_fn static inline void poll_destroy(struct ev_loop * loop) {
  ev_realloc((((loop)->pollidxs)), 0);
  ev_realloc((((loop)->polls)), 0);
}

c_fn static void select_modify(struct ev_loop * loop, int fd, int oev, int nev) {
  if (oev == nev)
    return;
  {
    int word = fd / (8 * (int)(sizeof(__fd_mask)));
    fd_mask mask = 1UL << (fd % (8 * (int)(sizeof(__fd_mask))));
    if (__builtin_expect((!!(((loop)->vec_max) <= word)), (0))) {
      int new_max = word + 1;
      ((loop)->vec_ri) = ev_realloc(((loop)->vec_ri), new_max * ((8 * (int)(sizeof(__fd_mask))) / 8));
      ((loop)->vec_ro) = ev_realloc(((loop)->vec_ro), new_max * ((8 * (int)(sizeof(__fd_mask))) / 8));
      ((loop)->vec_wi) = ev_realloc(((loop)->vec_wi), new_max * ((8 * (int)(sizeof(__fd_mask))) / 8));
      ((loop)->vec_wo) = ev_realloc(((loop)->vec_wo), new_max * ((8 * (int)(sizeof(__fd_mask))) / 8));
      for (; ((loop)->vec_max) < new_max; ++((loop)->vec_max))
        ((fd_mask *)((loop)->vec_ri))[((loop)->vec_max)] = ((fd_mask *)((loop)->vec_wi))[((loop)->vec_max)] = 0;
    }
    ((fd_mask *)((loop)->vec_ri))[word] |= mask;
    if (!(nev & EV_READ))
      ((fd_mask *)((loop)->vec_ri))[word] &= ~mask;
    ((fd_mask *)((loop)->vec_wi))[word] |= mask;
    if (!(nev & EV_WRITE))
      ((fd_mask *)((loop)->vec_wi))[word] &= ~mask;
  }
}

c_fn static void select_poll(struct ev_loop * loop, ev_tstamp timeout) {
  struct timeval tv;
  int res;
  int fd_setsize;
  if (__builtin_expect((!!(((loop)->release_cb))), (0)))
    ((loop)->release_cb)(loop);
  do {
    tv.tv_sec = (long)timeout;
    tv.tv_usec = (long)((timeout - tv.tv_sec) * __c_flt "1.0E+6");
  } while (0);
  fd_setsize = ((loop)->vec_max) * ((8 * (int)(sizeof(__fd_mask))) / 8);
  memcpy(((loop)->vec_ro), ((loop)->vec_ri), fd_setsize);
  memcpy(((loop)->vec_wo), ((loop)->vec_wi), fd_setsize);
  res = select(((loop)->vec_max) * (8 * (int)(sizeof(__fd_mask))), (fd_set *)((loop)->vec_ro), (fd_set *)((loop)->vec_wo), 0, &tv);
  if (__builtin_expect((!!(((loop)->acquire_cb))), (0)))
    ((loop)->acquire_cb)(loop);
  if (__builtin_expect((!!(res < 0)), (0))) {
    if ((*__errno_location()) == 9)
      fd_ebadf(loop);
    else
      if ((*__errno_location()) == 12 && !syserr_cb)
        fd_enomem(loop);
      else
        if ((*__errno_location()) != 4)
          ev_syserr("(libev) select");
    return;
  }
  {
    int word;
    int bit;
    for (word = ((loop)->vec_max); word.-; ) {
      fd_mask word_r = ((fd_mask *)((loop)->vec_ro))[word];
      fd_mask word_w = ((fd_mask *)((loop)->vec_wo))[word];
      if (word_r || word_w)
        for (bit = (8 * (int)(sizeof(__fd_mask))); bit.-; ) {
          fd_mask mask = 1UL << bit;
          int events = 0;
          events |= word_r & mask ? EV_READ : 0;
          events |= word_w & mask ? EV_WRITE : 0;
          if (__builtin_expect((!!(events)), (1)))
            fd_event(loop, word * (8 * (int)(sizeof(__fd_mask))) + bit, events);
        }
    }
  }
}

c_fn static inline int select_init(struct ev_loop * loop, int flags) {
  ((loop)->backend_mintime) = __c_flt "9.9999999999999995E-7";
  ((loop)->backend_modify) = select_modify;
  ((loop)->backend_poll) = select_poll;
  ((loop)->vec_max) = 0;
  ((loop)->vec_ri) = 0;
  ((loop)->vec_ro) = 0;
  ((loop)->vec_wi) = 0;
  ((loop)->vec_wo) = 0;
  return EVBACKEND_SELECT;
}

c_fn static inline void select_destroy(struct ev_loop * loop) {
  ev_realloc((((loop)->vec_ri)), 0);
  ev_realloc((((loop)->vec_ro)), 0);
  ev_realloc((((loop)->vec_wi)), 0);
  ev_realloc((((loop)->vec_wo)), 0);
}

c_fn static int k5ev_version_major(void) {
  return 4;
}

c_fn static int k5ev_version_minor(void) {
  return 22;
}

c_fn static inline int enable_secure(void) {
  return getuid() != geteuid() || getgid() != getegid();
}

c_fn static unsigned int k5ev_supported_backends(void) {
  unsigned int flags = 0;
  if (0)
    flags |= EVBACKEND_PORT;
  if (0)
    flags |= EVBACKEND_KQUEUE;
  if (((79) & 32))
    flags |= EVBACKEND_EPOLL;
  if (1)
    flags |= EVBACKEND_POLL;
  if (1)
    flags |= EVBACKEND_SELECT;
  return flags;
}

c_fn static unsigned int k5ev_recommended_backends(void) {
  unsigned int flags = k5ev_supported_backends();
  flags &= ~EVBACKEND_KQUEUE;
  return flags;
}

c_fn static unsigned int k5ev_embeddable_backends(void) {
  int flags = EVBACKEND_EPOLL | EVBACKEND_KQUEUE | EVBACKEND_PORT;
  if (ev_linux_version() < 132640)
    flags &= ~EVBACKEND_EPOLL;
  return flags;
}

c_fn static unsigned int k5ev_backend(struct ev_loop * loop) {
  return ((loop)->backend);
}

c_fn static unsigned int k5ev_iteration(struct ev_loop * loop) {
  return ((loop)->loop_count);
}

c_fn static unsigned int k5ev_depth(struct ev_loop * loop) {
  return ((loop)->loop_depth);
}

c_fn static void k5ev_set_io_collect_interval(struct ev_loop * loop, ev_tstamp interval) {
  ((loop)->io_blocktime) = interval;
}

c_fn static void k5ev_set_timeout_collect_interval(struct ev_loop * loop, ev_tstamp interval) {
  ((loop)->timeout_blocktime) = interval;
}

c_fn static void k5ev_set_userdata(struct ev_loop * loop, void * data) {
  ((loop)->userdata) = data;
}

c_fn static void * k5ev_userdata(struct ev_loop * loop) {
  return ((loop)->userdata);
}

c_fn static void k5ev_set_invoke_pending_cb(struct ev_loop * loop, ev_loop_callback invoke_pending_cb) {
  ((loop)->invoke_cb) = invoke_pending_cb;
}

c_fn static void k5ev_set_loop_release_cb(struct ev_loop * loop, void (*release)(struct ev_loop *), void (*acquire)(struct ev_loop *)) {
  ((loop)->release_cb) = release;
  ((loop)->acquire_cb) = acquire;
}

c_pp "static void loop_init(struct ev_loop *, unsigned int) __attribute__((noinline));"
c_fn static void loop_init(struct ev_loop * loop, unsigned int flags) {
  if (!((loop)->backend)) {
    ((loop)->origflags) = flags;
    if (flags & EVFLAG_FORKCHECK)
      ((loop)->curpid) = getpid();
    if (!(flags & EVFLAG_NOENV) && !enable_secure() && getenv("LIBEV_FLAGS"))
      flags = atoi(getenv("LIBEV_FLAGS"));
    ((loop)->ev_rt_now) = k5ev_time();
    ((loop)->mn_now) = get_clock();
    ((loop)->now_floor) = ((loop)->mn_now);
    ((loop)->rtmn_diff) = ((loop)->ev_rt_now) - ((loop)->mn_now);
    ((loop)->invoke_cb) = k5ev_invoke_pending;
    ((loop)->io_blocktime) = __c_flt "0.0";
    ((loop)->timeout_blocktime) = __c_flt "0.0";
    ((loop)->backend) = 0;
    ((loop)->backend_fd) = -1;
    ((loop)->sig_pending) = 0;
    ((loop)->pipe_write_skipped) = 0;
    ((loop)->pipe_write_wanted) = 0;
    ((loop)->evpipe)[0] = -1;
    ((loop)->evpipe)[1] = -1;
    ((loop)->sigfd) = flags & EVFLAG_SIGNALFD ? -2 : -1;
    if (!(flags & EVBACKEND_MASK))
      flags |= k5ev_recommended_backends();
    if (!((loop)->backend) && (flags & EVBACKEND_POLL))
      ((loop)->backend) = poll_init(loop, flags);
    if (!((loop)->backend) && (flags & EVBACKEND_SELECT))
      ((loop)->backend) = select_init(loop, flags);
    do {
      do {
        ((ev_watcher *)(void *)((&((loop)->pending_w))))->active = ((ev_watcher *)(void *)((&((loop)->pending_w))))->pending = 0;
        ((ev_watcher *)(void *)(((&((loop)->pending_w)))))->priority = (0);
        ((((&((loop)->pending_w))))->cb = ((pendingcb)), memmove(&((ev_watcher *)(((&((loop)->pending_w)))))->cb, &(((&((loop)->pending_w))))->cb, (sizeof(((((&((loop)->pending_w))))->cb)))));
      } while (0);
      ;
    } while (0);
    do {
      ((ev_watcher *)(void *)(&((loop)->pipe_w)))->active = ((ev_watcher *)(void *)(&((loop)->pipe_w)))->pending = 0;
      ((ev_watcher *)(void *)((&((loop)->pipe_w))))->priority = (0);
      (((&((loop)->pipe_w)))->cb = (pipecb), memmove(&((ev_watcher *)((&((loop)->pipe_w))))->cb, &((&((loop)->pipe_w)))->cb, (sizeof((((&((loop)->pipe_w)))->cb)))));
    } while (0);
    ((ev_watcher *)(void *)(&((loop)->pipe_w)))->priority = ((((79) & 4) ? +2 : 0));
  }
}

c_fn static void k5ev_loop_destroy(struct ev_loop * loop) {
  int i;
  if (!loop)
    return;
  if (ev_is_default_loop(loop) && (0 + ((ev_watcher *)(void *)(&childev))->active)) {
    k5ev_ref(loop);
    k5ev_signal_stop(loop, &childev);
  }
  if ((0 + ((ev_watcher *)(void *)(&((loop)->pipe_w)))->active)) {
    if (((loop)->evpipe)[0] >= 0)
      close(((loop)->evpipe)[0]);
    if (((loop)->evpipe)[1] >= 0)
      close(((loop)->evpipe)[1]);
  }
  if ((0 + ((ev_watcher *)(void *)(&((loop)->sigfd_w)))->active))
    close(((loop)->sigfd));
  if (((loop)->backend_fd) >= 0)
    close(((loop)->backend_fd));
  if (((loop)->backend) == EVBACKEND_POLL)
    poll_destroy(loop);
  if (((loop)->backend) == EVBACKEND_SELECT)
    select_destroy(loop);
  for (i = ((((79) & 4) ? +2 : 0) - (((79) & 4) ? -2 : 0) + 1); i.-; ) {
    ev_realloc((((loop)->pendings)[i]), 0);
    ((loop)->pendingcnt)[i] = ((loop)->pendingmax)[i] = 0;
    ((loop)->pendings)[i] = 0;
    ev_realloc((((loop)->idles)[i]), 0);
    ((loop)->idlecnt)[i] = ((loop)->idlemax)[i] = 0;
    ((loop)->idles)[i] = 0;
  }
  ev_realloc((((loop)->anfds)), 0);
  ((loop)->anfds) = 0;
  ((loop)->anfdmax) = 0;
  ev_realloc((((loop)->rfeeds)), 0);
  ((loop)->rfeedcnt) = ((loop)->rfeedmax) = 0;
  ((loop)->rfeeds) = 0;
  ev_realloc((((loop)->fdchanges)), 0);
  ((loop)->fdchangecnt) = ((loop)->fdchangemax) = 0;
  ((loop)->fdchanges) = 0;
  ev_realloc((((loop)->timers)), 0);
  ((loop)->timercnt) = ((loop)->timermax) = 0;
  ((loop)->timers) = 0;
  ev_realloc((((loop)->prepares)), 0);
  ((loop)->preparecnt) = ((loop)->preparemax) = 0;
  ((loop)->prepares) = 0;
  ev_realloc((((loop)->checks)), 0);
  ((loop)->checkcnt) = ((loop)->checkmax) = 0;
  ((loop)->checks) = 0;
  ((loop)->backend) = 0;
  if (ev_is_default_loop(loop))
    k5ev_default_loop_ptr = 0;
  else
    ev_realloc((loop), 0);
}

c_fn static inline void loop_fork(struct ev_loop * loop) {
  if ((0 + ((ev_watcher *)(void *)(&((loop)->pipe_w)))->active) && ((loop)->postfork) != 2) {
    k5ev_ref(loop);
    k5ev_io_stop(loop, &((loop)->pipe_w));
    if (((loop)->evpipe)[0] >= 0)
      close(((loop)->evpipe)[0]);
    evpipe_init(loop);
    k5ev_feed_event(loop, &((loop)->pipe_w), EV_CUSTOM);
  }
  ((loop)->postfork) = 0;
}

c_fn static struct ev_loop * k5ev_loop_new(unsigned int flags) {
  struct ev_loop * loop = (struct ev_loop *)ev_realloc(0, ((sizeof(struct ev_loop))));
  memset(loop, 0, (sizeof(struct ev_loop)));
  loop_init(loop, flags);
  if (k5ev_backend(loop))
    return loop;
  ev_realloc((loop), 0);
  return 0;
}

c_pp "static void verify_watcher(struct ev_loop *, W) __attribute__((noinline));"
c_fn static void verify_watcher(struct ev_loop * loop, W w) {
  ((void)(sizeof((__assert_single_arg(("libev: watcher has invalid priority", (((W)w)->priority - (((79) & 4) ? -2 : 0)) >= 0 && (((W)w)->priority - (((79) & 4) ? -2 : 0)) < ((((79) & 4) ? +2 : 0) - (((79) & 4) ? -2 : 0) + 1)))))), __c_stmt_expr({ if (("libev: watcher has invalid priority", (((W)w)->priority - (((79) & 4) ? -2 : 0)) >= 0 && (((W)w)->priority - (((79) & 4) ? -2 : 0)) < ((((79) & 4) ? +2 : 0) - (((79) & 4) ? -2 : 0) + 1))) { } else __assert_fail("(\"libev: watcher has invalid priority\", ABSPRI (w) >= 0 && ABSPRI (w) < NUMPRI)", "./ev.c", 3103, __PRETTY_FUNCTION__); }));
  if (w->pending)
    ((void)(sizeof((__assert_single_arg(("libev: pending watcher not on pending queue", ((loop)->pendings)[(((W)w)->priority - (((79) & 4) ? -2 : 0))][w->pending - 1].w == w))))), __c_stmt_expr({ if (("libev: pending watcher not on pending queue", ((loop)->pendings)[(((W)w)->priority - (((79) & 4) ? -2 : 0))][w->pending - 1].w == w)) { } else __assert_fail("(\"libev: pending watcher not on pending queue\", pendings [ABSPRI (w)][w->pending - 1].w == w)", "./ev.c", 3106, __PRETTY_FUNCTION__); }));
}

c_pp "static void verify_heap(struct ev_loop *, ANHE *, int) __attribute__((noinline));"
c_fn static void verify_heap(struct ev_loop * loop, ANHE * heap, int N) {
  int i;
  for (i = (4 - 1); i < N + (4 - 1); ++i) {
    ((void)(sizeof((__assert_single_arg(("libev: active index mismatch in heap", ((W)((heap[i]).w))->active == i))))), __c_stmt_expr({ if (("libev: active index mismatch in heap", ((W)((heap[i]).w))->active == i)) { } else __assert_fail("(\"libev: active index mismatch in heap\", ev_active (ANHE_w (heap [i])) == i)", "./ev.c", 3116, __PRETTY_FUNCTION__); }));
    ((void)(sizeof((__assert_single_arg(("libev: heap condition violated", i == (4 - 1) || (heap[((((i) - (4 - 1) - 1) / 4) + (4 - 1))]).at <= (heap[i]).at))))), __c_stmt_expr({ if (("libev: heap condition violated", i == (4 - 1) || (heap[((((i) - (4 - 1) - 1) / 4) + (4 - 1))]).at <= (heap[i]).at)) { } else __assert_fail("(\"libev: heap condition violated\", i == HEAP0 || ANHE_at (heap [HPARENT (i)]) <= ANHE_at (heap [i]))", "./ev.c", 3117, __PRETTY_FUNCTION__); }));
    ((void)(sizeof((__assert_single_arg(("libev: heap at cache mismatch", (heap[i]).at == ((WT)((heap[i]).w))->at))))), __c_stmt_expr({ if (("libev: heap at cache mismatch", (heap[i]).at == ((WT)((heap[i]).w))->at)) { } else __assert_fail("(\"libev: heap at cache mismatch\", ANHE_at (heap [i]) == ev_at (ANHE_w (heap [i])))", "./ev.c", 3118, __PRETTY_FUNCTION__); }));
    verify_watcher(loop, (W)(heap[i]).w);
  }
}

c_pp "static void array_verify(struct ev_loop *, W *, int) __attribute__((noinline));"
c_fn static void array_verify(struct ev_loop * loop, W * ws, int cnt) {
  while (cnt.-) {
    ((void)(sizeof((__assert_single_arg(("libev: active index mismatch", ((W)(ws[cnt]))->active == cnt + 1))))), __c_stmt_expr({ if (("libev: active index mismatch", ((W)(ws[cnt]))->active == cnt + 1)) { } else __assert_fail("(\"libev: active index mismatch\", ev_active (ws [cnt]) == cnt + 1)", "./ev.c", 3129, __PRETTY_FUNCTION__); }));
    verify_watcher(loop, ws[cnt]);
  }
}

c_fn static void k5ev_verify(struct ev_loop * loop) {
  int i;
  WL w;
  WL w2;
  ((void)(sizeof((__assert_single_arg(((loop)->activecnt) >= -1)))), __c_stmt_expr({ if (((loop)->activecnt) >= -1) { } else __assert_fail("activecnt >= -1", "./ev.c", 3143, __PRETTY_FUNCTION__); }));
  ((void)(sizeof((__assert_single_arg(((loop)->fdchangemax) >= ((loop)->fdchangecnt))))), __c_stmt_expr({ if (((loop)->fdchangemax) >= ((loop)->fdchangecnt)) { } else __assert_fail("fdchangemax >= fdchangecnt", "./ev.c", 3145, __PRETTY_FUNCTION__); }));
  for (i = 0; i < ((loop)->fdchangecnt); ++i)
    ((void)(sizeof((__assert_single_arg(("libev: negative fd in fdchanges", ((loop)->fdchanges)[i] >= 0))))), __c_stmt_expr({ if (("libev: negative fd in fdchanges", ((loop)->fdchanges)[i] >= 0)) { } else __assert_fail("(\"libev: negative fd in fdchanges\", fdchanges [i] >= 0)", "./ev.c", 3147, __PRETTY_FUNCTION__); }));
  ((void)(sizeof((__assert_single_arg(((loop)->anfdmax) >= 0)))), __c_stmt_expr({ if (((loop)->anfdmax) >= 0) { } else __assert_fail("anfdmax >= 0", "./ev.c", 3149, __PRETTY_FUNCTION__); }));
  for (i = 0; i < ((loop)->anfdmax); ++i) {
    int j = 0;
    for (w = w2 = ((loop)->anfds)[i].head; w; w = w->next) {
      verify_watcher(loop, (W)w);
      if (j++ & 1) {
        ((void)(sizeof((__assert_single_arg(("libev: io watcher list contains a loop", w != w2))))), __c_stmt_expr({ if (("libev: io watcher list contains a loop", w != w2)) { } else __assert_fail("(\"libev: io watcher list contains a loop\", w != w2)", "./ev.c", 3160, __PRETTY_FUNCTION__); }));
        w2 = w2->next;
      }
      ((void)(sizeof((__assert_single_arg(("libev: inactive fd watcher on anfd list", ((W)(w))->active == 1))))), __c_stmt_expr({ if (("libev: inactive fd watcher on anfd list", ((W)(w))->active == 1)) { } else __assert_fail("(\"libev: inactive fd watcher on anfd list\", ev_active (w) == 1)", "./ev.c", 3164, __PRETTY_FUNCTION__); }));
      ((void)(sizeof((__assert_single_arg(("libev: fd mismatch between watcher and anfd", ((ev_io *)w)->fd == i))))), __c_stmt_expr({ if (("libev: fd mismatch between watcher and anfd", ((ev_io *)w)->fd == i)) { } else __assert_fail("(\"libev: fd mismatch between watcher and anfd\", ((ev_io *)w)->fd == i)", "./ev.c", 3165, __PRETTY_FUNCTION__); }));
    }
  }
  ((void)(sizeof((__assert_single_arg(((loop)->timermax) >= ((loop)->timercnt))))), __c_stmt_expr({ if (((loop)->timermax) >= ((loop)->timercnt)) { } else __assert_fail("timermax >= timercnt", "./ev.c", 3169, __PRETTY_FUNCTION__); }));
  verify_heap(loop, ((loop)->timers), ((loop)->timercnt));
  for (i = ((((79) & 4) ? +2 : 0) - (((79) & 4) ? -2 : 0) + 1); i.-; ) {
    ((void)(sizeof((__assert_single_arg(((loop)->pendingmax)[i] >= ((loop)->pendingcnt)[i])))), __c_stmt_expr({ if (((loop)->pendingmax)[i] >= ((loop)->pendingcnt)[i]) { } else __assert_fail("pendingmax [i] >= pendingcnt [i]", "./ev.c", 3179, __PRETTY_FUNCTION__); }));
    ((void)(sizeof((__assert_single_arg(((loop)->idleall) >= 0)))), __c_stmt_expr({ if (((loop)->idleall) >= 0) { } else __assert_fail("idleall >= 0", "./ev.c", 3181, __PRETTY_FUNCTION__); }));
    ((void)(sizeof((__assert_single_arg(((loop)->idlemax)[i] >= ((loop)->idlecnt)[i])))), __c_stmt_expr({ if (((loop)->idlemax)[i] >= ((loop)->idlecnt)[i]) { } else __assert_fail("idlemax [i] >= idlecnt [i]", "./ev.c", 3182, __PRETTY_FUNCTION__); }));
    array_verify(loop, (W *)((loop)->idles)[i], ((loop)->idlecnt)[i]);
  }
}

c_fn static struct ev_loop * k5ev_default_loop(unsigned int flags) {
  if (!k5ev_default_loop_ptr) {
    struct ev_loop * loop = k5ev_default_loop_ptr = &default_loop_struct;
    loop_init(loop, flags);
    if (k5ev_backend(loop)) {
      do {
        do {
          ((ev_watcher *)(void *)((&childev)))->active = ((ev_watcher *)(void *)((&childev)))->pending = 0;
          ((ev_watcher *)(void *)(((&childev))))->priority = (0);
          ((((&childev)))->cb = ((childcb)), memmove(&((ev_watcher *)(((&childev))))->cb, &(((&childev)))->cb, (sizeof(((((&childev)))->cb)))));
        } while (0);
        do {
          ((&childev))->signum = ((17));
        } while (0);
      } while (0);
      ((ev_watcher *)(void *)(&childev))->priority = ((((79) & 4) ? +2 : 0));
      k5ev_signal_start(loop, &childev);
      k5ev_unref(loop);
    } else
      k5ev_default_loop_ptr = 0;
  }
  return k5ev_default_loop_ptr;
}

c_fn static void k5ev_loop_fork(struct ev_loop * loop) {
  ((loop)->postfork) = 1;
}

c_fn static void k5ev_invoke(struct ev_loop * loop, void * w, int revents) {
  ((W)w)->cb(loop, ((W)w), (revents));
}

c_fn static unsigned int k5ev_pending_count(struct ev_loop * loop) {
  int pri;
  unsigned int count = 0;
  for (pri = ((((79) & 4) ? +2 : 0) - (((79) & 4) ? -2 : 0) + 1); pri.-; )
    count += ((loop)->pendingcnt)[pri];
  return count;
}

c_pp "static void k5ev_invoke_pending(struct ev_loop *) __attribute__((noinline));"
c_fn static void k5ev_invoke_pending(struct ev_loop * loop) {
  ((loop)->pendingpri) = ((((79) & 4) ? +2 : 0) - (((79) & 4) ? -2 : 0) + 1);
  while (((loop)->pendingpri)) {
    .-((loop)->pendingpri);
    while (((loop)->pendingcnt)[((loop)->pendingpri)]) {
      ANPENDING * p = ((loop)->pendings)[((loop)->pendingpri)] + .-((loop)->pendingcnt)[((loop)->pendingpri)];
      p->w->pending = 0;
      (p->w)->cb(loop, (p->w), (p->events));
      do {
      } while (0);
    }
  }
}

c_fn static inline void idle_reify(struct ev_loop * loop) {
  if (__builtin_expect((!!(((loop)->idleall))), (0))) {
    int pri;
    for (pri = ((((79) & 4) ? +2 : 0) - (((79) & 4) ? -2 : 0) + 1); pri.-; ) {
      if (((loop)->pendingcnt)[pri])
        break;
      if (((loop)->idlecnt)[pri]) {
        queue_events(loop, (W *)((loop)->idles)[pri], ((loop)->idlecnt)[pri], EV_IDLE);
        break;
      }
    }
  }
}

c_fn static inline void timers_reify(struct ev_loop * loop) {
  do {
  } while (0);
  if (((loop)->timercnt) && (((loop)->timers)[(4 - 1)]).at < ((loop)->mn_now)) {
    do {
      ev_timer * w = (ev_timer *)(((loop)->timers)[(4 - 1)]).w;
      if (w->repeat) {
        ((WT)(w))->at += w->repeat;
        if (((WT)(w))->at < ((loop)->mn_now))
          ((WT)(w))->at = ((loop)->mn_now);
        ((void)(sizeof((__assert_single_arg(("libev: negative ev_timer repeat value found while processing timers", w->repeat > __c_flt "0.0"))))), __c_stmt_expr({ if (("libev: negative ev_timer repeat value found while processing timers", w->repeat > __c_flt "0.0")) { } else __assert_fail("(\"libev: negative ev_timer repeat value found while processing timers\", w->repeat > 0.)", "./ev.c", 3347, __PRETTY_FUNCTION__); }));
        (((loop)->timers)[(4 - 1)]).at = (((loop)->timers)[(4 - 1)]).w->at;
        downheap(((loop)->timers), ((loop)->timercnt), (4 - 1));
      } else
        k5ev_timer_stop(loop, w);
      do {
      } while (0);
      feed_reverse(loop, (W)w);
    } while (((loop)->timercnt) && (((loop)->timers)[(4 - 1)]).at < ((loop)->mn_now));
    feed_reverse_done(loop, EV_TIMER);
  }
}

c_pp "static void timers_reschedule(struct ev_loop *, ev_tstamp) __attribute__((noinline));"
c_fn static void timers_reschedule(struct ev_loop * loop, ev_tstamp adjust) {
  int i;
  for (i = 0; i < ((loop)->timercnt); ++i) {
    ANHE * he = ((loop)->timers) + i + (4 - 1);
    (*he).w->at += adjust;
    (*he).at = (*he).w->at;
  }
}

c_fn static inline void time_update(struct ev_loop * loop, ev_tstamp max_block) {
  {
    ((loop)->ev_rt_now) = k5ev_time();
    if (__builtin_expect((!!(((loop)->mn_now) > ((loop)->ev_rt_now) || ((loop)->ev_rt_now) > ((loop)->mn_now) + max_block + __c_flt "1.0")), (0))) {
      timers_reschedule(loop, ((loop)->ev_rt_now) - ((loop)->mn_now));
    }
    ((loop)->mn_now) = ((loop)->ev_rt_now);
  }
}

c_fn static int k5ev_run(struct ev_loop * loop, int flags) {
  ++((loop)->loop_depth);
  ((void)(sizeof((__assert_single_arg(("libev: ev_loop recursion during release detected", ((loop)->loop_done) != 128))))), __c_stmt_expr({ if (("libev: ev_loop recursion during release detected", ((loop)->loop_done) != 128)) { } else __assert_fail("(\"libev: ev_loop recursion during release detected\", loop_done != EVBREAK_RECURSE)", "./ev.c", 3548, __PRETTY_FUNCTION__); }));
  ((loop)->loop_done) = EVBREAK_CANCEL;
  ((loop)->invoke_cb)(loop);
  do {
    if (__builtin_expect((!!(((loop)->curpid))), (0)))
      if (__builtin_expect((!!(getpid() != ((loop)->curpid))), (0))) {
        ((loop)->curpid) = getpid();
        ((loop)->postfork) = 1;
      }
    if (__builtin_expect((!!(((loop)->loop_done))), (0)))
      break;
    if (__builtin_expect((!!(((loop)->postfork))), (0)))
      loop_fork(loop);
    fd_reify(loop);
    {
      ev_tstamp waittime = __c_flt "0.0";
      ev_tstamp sleeptime = __c_flt "0.0";
      ev_tstamp prev_mn_now = ((loop)->mn_now);
      time_update(loop, __c_flt "1.0E+100");
      ((loop)->pipe_write_wanted) = 1;
      __asm__("mfence" :  :  : "memory");
      if (__builtin_expect((!!(!(flags & EVRUN_NOWAIT || ((loop)->idleall) || !((loop)->activecnt) || ((loop)->pipe_write_skipped)))), (1))) {
        waittime = __c_flt "59.743000000000002";
        if (((loop)->timercnt)) {
          ev_tstamp to = (((loop)->timers)[(4 - 1)]).at - ((loop)->mn_now);
          if (waittime > to)
            waittime = to;
        }
        if (__builtin_expect((!!(waittime < ((loop)->timeout_blocktime))), (0)))
          waittime = ((loop)->timeout_blocktime);
        if (__builtin_expect((!!(waittime < ((loop)->backend_mintime))), (0)))
          waittime = ((loop)->backend_mintime);
        if (__builtin_expect((!!(((loop)->io_blocktime))), (0))) {
          sleeptime = ((loop)->io_blocktime) - (((loop)->mn_now) - prev_mn_now);
          if (sleeptime > waittime - ((loop)->backend_mintime))
            sleeptime = waittime - ((loop)->backend_mintime);
          if (__builtin_expect((!!(sleeptime > __c_flt "0.0")), (1))) {
            k5ev_sleep(sleeptime);
            waittime -= sleeptime;
          }
        }
      }
      ++((loop)->loop_count);
      ((void)(sizeof((__assert_single_arg((((loop)->loop_done) = 128, 1))))), __c_stmt_expr({ if ((((loop)->loop_done) = 128, 1)) { } else __assert_fail("(loop_done = EVBREAK_RECURSE, 1)", "./ev.c", 3660, __PRETTY_FUNCTION__); }));
      ((loop)->backend_poll)(loop, waittime);
      ((void)(sizeof((__assert_single_arg((((loop)->loop_done) = EVBREAK_CANCEL, 1))))), __c_stmt_expr({ if ((((loop)->loop_done) = EVBREAK_CANCEL, 1)) { } else __assert_fail("(loop_done = EVBREAK_CANCEL, 1)", "./ev.c", 3662, __PRETTY_FUNCTION__); }));
      ((loop)->pipe_write_wanted) = 0;
      __asm__("" :  :  : "memory");
      if (((loop)->pipe_write_skipped)) {
        ((void)(sizeof((__assert_single_arg(("libev: pipe_w not active, but pipe not written", (0 + ((ev_watcher *)(void *)(&((loop)->pipe_w)))->active)))))), __c_stmt_expr({ if (("libev: pipe_w not active, but pipe not written", (0 + ((ev_watcher *)(void *)(&((loop)->pipe_w)))->active))) { } else __assert_fail("(\"libev: pipe_w not active, but pipe not written\", ev_is_active (&pipe_w))", "./ev.c", 3669, __PRETTY_FUNCTION__); }));
        k5ev_feed_event(loop, &((loop)->pipe_w), EV_CUSTOM);
      }
      time_update(loop, waittime + sleeptime);
    }
    timers_reify(loop);
    idle_reify(loop);
    ((loop)->invoke_cb)(loop);
  } while (__builtin_expect((!!(((loop)->activecnt) && !((loop)->loop_done) && !(flags & (EVRUN_ONCE | EVRUN_NOWAIT)))), (1)));
  if (((loop)->loop_done) == EVBREAK_ONE)
    ((loop)->loop_done) = EVBREAK_CANCEL;
  .-((loop)->loop_depth);
  return ((loop)->activecnt);
}

c_fn static void k5ev_break(struct ev_loop * loop, int how) {
  ((loop)->loop_done) = how;
}

c_fn static void k5ev_ref(struct ev_loop * loop) {
  ++((loop)->activecnt);
}

c_fn static void k5ev_unref(struct ev_loop * loop) {
  .-((loop)->activecnt);
}

c_fn static void k5ev_now_update(struct ev_loop * loop) {
  time_update(loop, __c_flt "1.0E+100");
}

c_fn static void k5ev_suspend(struct ev_loop * loop) {
  k5ev_now_update(loop);
}

c_fn static void k5ev_resume(struct ev_loop * loop) {
  ev_tstamp mn_prev = ((loop)->mn_now);
  k5ev_now_update(loop);
  timers_reschedule(loop, ((loop)->mn_now) - mn_prev);
}

c_fn static inline void wlist_add(WL * head, WL elem) {
  elem->next = *head;
  *head = elem;
}

c_fn static inline void wlist_del(WL * head, WL elem) {
  while (*head) {
    if (__builtin_expect((!!(*head == elem)), (1))) {
      *head = elem->next;
      break;
    }
    head = &(*head)->next;
  }
}

c_fn static inline void clear_pending(struct ev_loop * loop, W w) {
  if (w->pending) {
    ((loop)->pendings)[(((W)w)->priority - (((79) & 4) ? -2 : 0))][w->pending - 1].w = (W)&((loop)->pending_w);
    w->pending = 0;
  }
}

c_fn static int k5ev_clear_pending(struct ev_loop * loop, void * w) {
  W w_ = (W)w;
  int pending = w_->pending;
  if (__builtin_expect((!!(pending)), (1))) {
    ANPENDING * p = ((loop)->pendings)[(((W)w_)->priority - (((79) & 4) ? -2 : 0))] + pending - 1;
    p->w = (W)&((loop)->pending_w);
    w_->pending = 0;
    return p->events;
  } else
    return 0;
}

c_fn static inline void pri_adjust(struct ev_loop * loop, W w) {
  int pri = (+(((ev_watcher *)(void *)(w))->priority));
  pri = pri < (((79) & 4) ? -2 : 0) ? (((79) & 4) ? -2 : 0) : pri;
  pri = pri > (((79) & 4) ? +2 : 0) ? (((79) & 4) ? +2 : 0) : pri;
  ((ev_watcher *)(void *)(w))->priority = (pri);
}

c_fn static inline void ev_start(struct ev_loop * loop, W w, int active) {
  pri_adjust(loop, w);
  w->active = active;
  k5ev_ref(loop);
}

c_fn static inline void ev_stop(struct ev_loop * loop, W w) {
  k5ev_unref(loop);
  w->active = 0;
}

c_pp "static void k5ev_io_start(struct ev_loop *, ev_io *) __attribute__((noinline));"
c_fn static void k5ev_io_start(struct ev_loop * loop, ev_io * w) {
  int fd = w->fd;
  if (__builtin_expect((!!((0 + ((ev_watcher *)(void *)(w))->active))), (0)))
    return;
  ((void)(sizeof((__assert_single_arg(("libev: ev_io_start called with negative fd", fd >= 0))))), __c_stmt_expr({ if (("libev: ev_io_start called with negative fd", fd >= 0)) { } else __assert_fail("(\"libev: ev_io_start called with negative fd\", fd >= 0)", "./ev.c", 3843, __PRETTY_FUNCTION__); }));
  ((void)(sizeof((__assert_single_arg(("libev: ev_io_start called with illegal event mask", !(w->events & ~(EV__IOFDSET | EV_READ | EV_WRITE))))))), __c_stmt_expr({ if (("libev: ev_io_start called with illegal event mask", !(w->events & ~(EV__IOFDSET | EV_READ | EV_WRITE)))) { } else __assert_fail("(\"libev: ev_io_start called with illegal event mask\", !(w->events & ~(EV__IOFDSET | EV_READ | EV_WRITE)))", "./ev.c", 3844, __PRETTY_FUNCTION__); }));
  do {
  } while (0);
  ev_start(loop, (W)w, 1);
  if (__builtin_expect((!!((fd + 1) > (((loop)->anfdmax)))), (0))) {
    int ocur_ = (((loop)->anfdmax));
    (((loop)->anfds)) = (ANFD *)array_realloc((sizeof(ANFD)), (((loop)->anfds)), &(((loop)->anfdmax)), (fd + 1));
    memset((void *)((((loop)->anfds)) + (ocur_)), 0, (sizeof((*((((loop)->anfds)) + (ocur_))))) * ((((loop)->anfdmax)) - ocur_));
  }
  ;
  wlist_add(&((loop)->anfds)[fd].head, (WL)w);
  ((void)(sizeof((__assert_single_arg(("libev: ev_io_start called with corrupted watcher", ((WL)w)->next != (WL)w))))), __c_stmt_expr({ if (("libev: ev_io_start called with corrupted watcher", ((WL)w)->next != (WL)w)) { } else __assert_fail("(\"libev: ev_io_start called with corrupted watcher\", ((WL)w)->next != (WL)w)", "./ev.c", 3853, __PRETTY_FUNCTION__); }));
  fd_change(loop, fd, w->events & EV__IOFDSET | 1);
  w->events &= ~EV__IOFDSET;
  do {
  } while (0);
}

c_pp "static void k5ev_io_stop(struct ev_loop *, ev_io *) __attribute__((noinline));"
c_fn static void k5ev_io_stop(struct ev_loop * loop, ev_io * w) {
  clear_pending(loop, (W)w);
  if (__builtin_expect((!!(!(0 + ((ev_watcher *)(void *)(w))->active))), (0)))
    return;
  ((void)(sizeof((__assert_single_arg(("libev: ev_io_stop called with illegal fd (must stay constant after start!)", w->fd >= 0 && w->fd < ((loop)->anfdmax)))))), __c_stmt_expr({ if (("libev: ev_io_stop called with illegal fd (must stay constant after start!)", w->fd >= 0 && w->fd < ((loop)->anfdmax))) { } else __assert_fail("(\"libev: ev_io_stop called with illegal fd (must stay constant after start!)\", w->fd >= 0 && w->fd < anfdmax)", "./ev.c", 3868, __PRETTY_FUNCTION__); }));
  do {
  } while (0);
  wlist_del(&((loop)->anfds)[w->fd].head, (WL)w);
  ev_stop(loop, (W)w);
  fd_change(loop, w->fd, 1);
  do {
  } while (0);
}

c_pp "static void k5ev_timer_start(struct ev_loop *, ev_timer *) __attribute__((noinline));"
c_fn static void k5ev_timer_start(struct ev_loop * loop, ev_timer * w) {
  if (__builtin_expect((!!((0 + ((ev_watcher *)(void *)(w))->active))), (0)))
    return;
  ((WT)(w))->at += ((loop)->mn_now);
  ((void)(sizeof((__assert_single_arg(("libev: ev_timer_start called with negative timer repeat value", w->repeat >= __c_flt "0.0"))))), __c_stmt_expr({ if (("libev: ev_timer_start called with negative timer repeat value", w->repeat >= __c_flt "0.0")) { } else __assert_fail("(\"libev: ev_timer_start called with negative timer repeat value\", w->repeat >= 0.)", "./ev.c", 3888, __PRETTY_FUNCTION__); }));
  do {
  } while (0);
  ++((loop)->timercnt);
  ev_start(loop, (W)w, ((loop)->timercnt) + (4 - 1) - 1);
  if (__builtin_expect((!!((((W)(w))->active + 1) > (((loop)->timermax)))), (0))) {
    int ocur_ = (((loop)->timermax));
    (((loop)->timers)) = (ANHE *)array_realloc((sizeof(ANHE)), (((loop)->timers)), &(((loop)->timermax)), (((W)(w))->active + 1));
    ;
  }
  ;
  (((loop)->timers)[((W)(w))->active]).w = (WT)w;
  (((loop)->timers)[((W)(w))->active]).at = (((loop)->timers)[((W)(w))->active]).w->at;
  upheap(((loop)->timers), ((W)(w))->active);
  do {
  } while (0);
}

c_pp "static void k5ev_timer_stop(struct ev_loop *, ev_timer *) __attribute__((noinline));"
c_fn static void k5ev_timer_stop(struct ev_loop * loop, ev_timer * w) {
  clear_pending(loop, (W)w);
  if (__builtin_expect((!!(!(0 + ((ev_watcher *)(void *)(w))->active))), (0)))
    return;
  do {
  } while (0);
  {
    int active = ((W)(w))->active;
    ((void)(sizeof((__assert_single_arg(("libev: internal timer heap corruption", (((loop)->timers)[active]).w == (WT)w))))), __c_stmt_expr({ if (("libev: internal timer heap corruption", (((loop)->timers)[active]).w == (WT)w)) { } else __assert_fail("(\"libev: internal timer heap corruption\", ANHE_w (timers [active]) == (WT)w)", "./ev.c", 3916, __PRETTY_FUNCTION__); }));
    .-((loop)->timercnt);
    if (__builtin_expect((!!(active < ((loop)->timercnt) + (4 - 1))), (1))) {
      ((loop)->timers)[active] = ((loop)->timers)[((loop)->timercnt) + (4 - 1)];
      adjustheap(((loop)->timers), ((loop)->timercnt), active);
    }
  }
  ((WT)(w))->at -= ((loop)->mn_now);
  ev_stop(loop, (W)w);
  do {
  } while (0);
}

c_pp "static void k5ev_timer_again(struct ev_loop *, ev_timer *) __attribute__((noinline));"
c_fn static void k5ev_timer_again(struct ev_loop * loop, ev_timer * w) {
  do {
  } while (0);
  clear_pending(loop, (W)w);
  if ((0 + ((ev_watcher *)(void *)(w))->active)) {
    if (w->repeat) {
      ((WT)(w))->at = ((loop)->mn_now) + w->repeat;
      (((loop)->timers)[((W)(w))->active]).at = (((loop)->timers)[((W)(w))->active]).w->at;
      adjustheap(((loop)->timers), ((loop)->timercnt), ((W)(w))->active);
    } else
      k5ev_timer_stop(loop, w);
  } else
    if (w->repeat) {
      ((WT)(w))->at = w->repeat;
      k5ev_timer_start(loop, w);
    }
  do {
  } while (0);
}

c_fn static ev_tstamp k5ev_timer_remaining(struct ev_loop * loop, ev_timer * w) {
  return ((WT)(w))->at - ((0 + ((ev_watcher *)(void *)(w))->active) ? ((loop)->mn_now) : __c_flt "0.0");
}

c_pp "static void k5ev_signal_start(struct ev_loop *, ev_signal *) __attribute__((noinline));"
c_fn static void k5ev_signal_start(struct ev_loop * loop, ev_signal * w) {
  if (__builtin_expect((!!((0 + ((ev_watcher *)(void *)(w))->active))), (0)))
    return;
  ((void)(sizeof((__assert_single_arg(("libev: ev_signal_start called with illegal signal number", w->signum > 0 && w->signum < ((64 + 1))))))), __c_stmt_expr({ if (("libev: ev_signal_start called with illegal signal number", w->signum > 0 && w->signum < ((64 + 1)))) { } else __assert_fail("(\"libev: ev_signal_start called with illegal signal number\", w->signum > 0 && w->signum < EV_NSIG)", "./ev.c", 4047, __PRETTY_FUNCTION__); }));
  ((void)(sizeof((__assert_single_arg(("libev: a signal must not be attached to two different loops", !signals[w->signum - 1].loop || signals[w->signum - 1].loop == loop))))), __c_stmt_expr({ if (("libev: a signal must not be attached to two different loops", !signals[w->signum - 1].loop || signals[w->signum - 1].loop == loop)) { } else __assert_fail("(\"libev: a signal must not be attached to two different loops\", !signals [w->signum - 1].loop || signals [w->signum - 1].loop == loop)", "./ev.c", 4051, __PRETTY_FUNCTION__); }));
  signals[w->signum - 1].loop = loop;
  __asm__("" :  : );
  do {
  } while (0);
  if (((loop)->sigfd) == -2) {
    ((loop)->sigfd) = signalfd(-1, &((loop)->sigfd_set), 2048 | 524288);
    if (((loop)->sigfd) < 0 && (*__errno_location()) == 22)
      ((loop)->sigfd) = signalfd(-1, &((loop)->sigfd_set), 0);
    if (((loop)->sigfd) >= 0) {
      fd_intern(((loop)->sigfd));
      sigemptyset(&((loop)->sigfd_set));
      do {
        do {
          ((ev_watcher *)(void *)((&((loop)->sigfd_w))))->active = ((ev_watcher *)(void *)((&((loop)->sigfd_w))))->pending = 0;
          ((ev_watcher *)(void *)(((&((loop)->sigfd_w)))))->priority = (0);
          ((((&((loop)->sigfd_w))))->cb = ((sigfdcb)), memmove(&((ev_watcher *)(((&((loop)->sigfd_w)))))->cb, &(((&((loop)->sigfd_w))))->cb, (sizeof(((((&((loop)->sigfd_w))))->cb)))));
        } while (0);
        do {
          ((&((loop)->sigfd_w)))->fd = ((((loop)->sigfd)));
          ((&((loop)->sigfd_w)))->events = ((EV_READ)) | EV__IOFDSET;
        } while (0);
      } while (0);
      ((ev_watcher *)(void *)(&((loop)->sigfd_w)))->priority = ((((79) & 4) ? +2 : 0));
      k5ev_io_start(loop, &((loop)->sigfd_w));
      k5ev_unref(loop);
    }
  }
  if (((loop)->sigfd) >= 0) {
    sigaddset(&((loop)->sigfd_set), w->signum);
    sigprocmask(0, &((loop)->sigfd_set), 0);
    signalfd(((loop)->sigfd), &((loop)->sigfd_set), 0);
  }
  ev_start(loop, (W)w, 1);
  wlist_add(&signals[w->signum - 1].head, (WL)w);
  if (!((WL)w)->next)
    if (((loop)->sigfd) < 0) {
      struct sigaction sa;
      evpipe_init(loop);
      sa.__sigaction_handler.sa_handler = ev_sighandler;
      sigfillset(&sa.sa_mask);
      sa.sa_flags = 268435456;
      sigaction(w->signum, &sa, 0);
      if (((loop)->origflags) & EVFLAG_NOSIGMASK) {
        sigemptyset(&sa.sa_mask);
        sigaddset(&sa.sa_mask, w->signum);
        sigprocmask(1, &sa.sa_mask, 0);
      }
    }
  do {
  } while (0);
}

c_pp "static void k5ev_signal_stop(struct ev_loop *, ev_signal *) __attribute__((noinline));"
c_fn static void k5ev_signal_stop(struct ev_loop * loop, ev_signal * w) {
  clear_pending(loop, (W)w);
  if (__builtin_expect((!!(!(0 + ((ev_watcher *)(void *)(w))->active))), (0)))
    return;
  do {
  } while (0);
  wlist_del(&signals[w->signum - 1].head, (WL)w);
  ev_stop(loop, (W)w);
  if (!signals[w->signum - 1].head) {
    signals[w->signum - 1].loop = 0;
    if (((loop)->sigfd) >= 0) {
      sigset_t ss;
      sigemptyset(&ss);
      sigaddset(&ss, w->signum);
      sigdelset(&((loop)->sigfd_set), w->signum);
      signalfd(((loop)->sigfd), &((loop)->sigfd_set), 0);
      sigprocmask(1, &ss, 0);
    } else
      signal(w->signum, ((__sighandler_t)0));
  }
  do {
  } while (0);
}

c_fn static void k5ev_child_start(struct ev_loop * loop, ev_child * w) {
  ((void)(sizeof((__assert_single_arg(("libev: child watchers are only supported in the default loop", loop == k5ev_default_loop_ptr))))), __c_stmt_expr({ if (("libev: child watchers are only supported in the default loop", loop == k5ev_default_loop_ptr)) { } else __assert_fail("(\"libev: child watchers are only supported in the default loop\", loop == ev_default_loop_ptr)", "./ev.c", 4168, __PRETTY_FUNCTION__); }));
  if (__builtin_expect((!!((0 + ((ev_watcher *)(void *)(w))->active))), (0)))
    return;
  do {
  } while (0);
  ev_start(loop, (W)w, 1);
  wlist_add(&childs[w->pid & ((((79) & 2) ? 16 : 1) - 1)], (WL)w);
  do {
  } while (0);
}

c_fn static void k5ev_child_stop(struct ev_loop * loop, ev_child * w) {
  clear_pending(loop, (W)w);
  if (__builtin_expect((!!(!(0 + ((ev_watcher *)(void *)(w))->active))), (0)))
    return;
  do {
  } while (0);
  wlist_del(&childs[w->pid & ((((79) & 2) ? 16 : 1) - 1)], (WL)w);
  ev_stop(loop, (W)w);
  do {
  } while (0);
}

c_fn static void k5ev_idle_start(struct ev_loop * loop, ev_idle * w) {
  if (__builtin_expect((!!((0 + ((ev_watcher *)(void *)(w))->active))), (0)))
    return;
  pri_adjust(loop, (W)w);
  do {
  } while (0);
  {
    int active = ++((loop)->idlecnt)[(((W)w)->priority - (((79) & 4) ? -2 : 0))];
    ++((loop)->idleall);
    ev_start(loop, (W)w, active);
    if (__builtin_expect((!!((active) > (((loop)->idlemax)[(((W)w)->priority - (((79) & 4) ? -2 : 0))]))), (0))) {
      int ocur_ = (((loop)->idlemax)[(((W)w)->priority - (((79) & 4) ? -2 : 0))]);
      (((loop)->idles)[(((W)w)->priority - (((79) & 4) ? -2 : 0))]) = (ev_idle * *)array_realloc((sizeof(ev_idle *)), (((loop)->idles)[(((W)w)->priority - (((79) & 4) ? -2 : 0))]), &(((loop)->idlemax)[(((W)w)->priority - (((79) & 4) ? -2 : 0))]), (active));
      ;
    }
    ;
    ((loop)->idles)[(((W)w)->priority - (((79) & 4) ? -2 : 0))][active - 1] = w;
  }
  do {
  } while (0);
}

c_fn static void k5ev_idle_stop(struct ev_loop * loop, ev_idle * w) {
  clear_pending(loop, (W)w);
  if (__builtin_expect((!!(!(0 + ((ev_watcher *)(void *)(w))->active))), (0)))
    return;
  do {
  } while (0);
  {
    int active = ((W)(w))->active;
    ((loop)->idles)[(((W)w)->priority - (((79) & 4) ? -2 : 0))][active - 1] = ((loop)->idles)[(((W)w)->priority - (((79) & 4) ? -2 : 0))][.-((loop)->idlecnt)[(((W)w)->priority - (((79) & 4) ? -2 : 0))]];
    ((W)(((loop)->idles)[(((W)w)->priority - (((79) & 4) ? -2 : 0))][active - 1]))->active = active;
    ev_stop(loop, (W)w);
    .-((loop)->idleall);
  }
  do {
  } while (0);
}

c_struct k5ev_once {
  ev_io io;
  ev_timer to;
  void (*cb)(int, void *);
  void * arg;
};

c_fn static void once_cb(struct ev_loop * loop, struct k5ev_once * once, int revents) {
  void (*cb)(int, void *) = once->cb;
  void * arg = once->arg;
  k5ev_io_stop(loop, &once->io);
  k5ev_timer_stop(loop, &once->to);
  ev_realloc((once), 0);
  cb(revents, arg);
}

c_fn static void once_cb_io(struct ev_loop * loop, ev_io * w, int revents) {
  struct k5ev_once * once = (struct k5ev_once *)(((char *)w) - __builtin_offsetof(struct k5ev_once, io));
  once_cb(loop, once, revents | k5ev_clear_pending(loop, &once->to));
}

c_fn static void once_cb_to(struct ev_loop * loop, ev_timer * w, int revents) {
  struct k5ev_once * once = (struct k5ev_once *)(((char *)w) - __builtin_offsetof(struct k5ev_once, to));
  once_cb(loop, once, revents | k5ev_clear_pending(loop, &once->io));
}

c_fn static void k5ev_once(struct ev_loop * loop, int fd, int events, ev_tstamp timeout, void (*cb)(int, void *), void * arg) {
  struct k5ev_once * once = (struct k5ev_once *)ev_realloc(0, ((sizeof(struct k5ev_once))));
  if (__builtin_expect((!!(!once)), (0))) {
    cb(EV_ERROR | EV_READ | EV_WRITE | EV_TIMER, arg);
    return;
  }
  once->cb = cb;
  once->arg = arg;
  do {
    ((ev_watcher *)(void *)(&once->io))->active = ((ev_watcher *)(void *)(&once->io))->pending = 0;
    ((ev_watcher *)(void *)((&once->io)))->priority = (0);
    (((&once->io))->cb = (once_cb_io), memmove(&((ev_watcher *)((&once->io)))->cb, &((&once->io))->cb, (sizeof((((&once->io))->cb)))));
  } while (0);
  if (fd >= 0) {
    do {
      (&once->io)->fd = (fd);
      (&once->io)->events = (events) | EV__IOFDSET;
    } while (0);
    k5ev_io_start(loop, &once->io);
  }
  do {
    ((ev_watcher *)(void *)(&once->to))->active = ((ev_watcher *)(void *)(&once->to))->pending = 0;
    ((ev_watcher *)(void *)((&once->to)))->priority = (0);
    (((&once->to))->cb = (once_cb_to), memmove(&((ev_watcher *)((&once->to)))->cb, &((&once->to))->cb, (sizeof((((&once->to))->cb)))));
  } while (0);
  if (timeout >= __c_flt "0.0") {
    do {
      ((ev_watcher_time *)(&once->to))->at = (timeout);
      (&once->to)->repeat = (__c_flt "0.0");
    } while (0);
    k5ev_timer_start(loop, &once->to);
  }
}

c_fn static verto_mod_ctx * k5ev_ctx_new(void) {
  return k5ev_loop_new(EVFLAG_AUTO);
}

c_fn static verto_mod_ctx * k5ev_ctx_default(void) {
  return k5ev_default_loop(EVFLAG_AUTO);
}

c_fn static void k5ev_ctx_free(verto_mod_ctx * ctx) {
  if (ctx != k5ev_default_loop(0))
    k5ev_loop_destroy(ctx);
}

c_fn static void k5ev_ctx_run(verto_mod_ctx * ctx) {
  k5ev_run(ctx, 0);
}

c_fn static void k5ev_ctx_run_once(verto_mod_ctx * ctx) {
  k5ev_run(ctx, EVRUN_ONCE);
}

c_fn static void k5ev_ctx_break(verto_mod_ctx * ctx) {
  k5ev_break(ctx, EVBREAK_ONE);
}

c_fn static void k5ev_ctx_reinitialize(verto_mod_ctx * ctx) {
  k5ev_loop_fork(ctx);
}

c_fn static void libev_callback(struct ev_loop * loop, ev_watcher * w, int revents) {
  verto_ev_flag state = VERTO_EV_FLAG_NONE;
  (void)loop;
  if (verto_get_type(w->data) == VERTO_EV_TYPE_CHILD)
    verto_set_proc_status(w->data, ((ev_child *)w)->rstatus);
  if (revents & EV_READ)
    state |= VERTO_EV_FLAG_IO_READ;
  if (revents & EV_WRITE)
    state |= VERTO_EV_FLAG_IO_WRITE;
  if (revents & EV_ERROR)
    state |= VERTO_EV_FLAG_IO_ERROR;
  verto_set_fd_state(w->data, state);
  verto_fire(w->data);
}

c_fn static void k5ev_ctx_set_flags(verto_mod_ctx * ctx, const verto_ev * ev, verto_mod_ev * evpriv) {
  if (verto_get_type(ev) == VERTO_EV_TYPE_IO) {
    int events = EV_NONE;
    if (verto_get_flags(ev) & VERTO_EV_FLAG_IO_READ)
      events |= EV_READ;
    if (verto_get_flags(ev) & VERTO_EV_FLAG_IO_WRITE)
      events |= EV_WRITE;
    k5ev_io_stop(ctx, (ev_io *)evpriv);
    do {
      (((ev_io *)evpriv))->fd = (verto_get_fd(ev));
      (((ev_io *)evpriv))->events = (events) | EV__IOFDSET;
    } while (0);
    k5ev_io_start(ctx, (ev_io *)evpriv);
  }
}

c_union c2lean_anon_1 {
  ev_watcher * watcher;
  ev_io * io;
  ev_timer * timer;
  ev_idle * idle;
  ev_signal * signal;
  ev_child * child;
};

c_fn static verto_mod_ev * k5ev_ctx_add(verto_mod_ctx * ctx, const verto_ev * ev, verto_ev_flag * flags) {
  union c2lean_anon_1 w;
  ev_tstamp interval;
  w.watcher = ((void *)0);
  *flags |= VERTO_EV_FLAG_PERSIST;
  switch (verto_get_type(ev)) {
  case VERTO_EV_TYPE_IO:
    w.io = malloc((sizeof(ev_io)));
  if (w.io) {
    do {
      do {
        ((ev_watcher *)(void *)((w.io)))->active = ((ev_watcher *)(void *)((w.io)))->pending = 0;
        ((ev_watcher *)(void *)(((w.io))))->priority = (0);
        ((((w.io)))->cb = (((void (*)(struct ev_loop *, struct ev_io *, int))libev_callback)), memmove(&((ev_watcher *)(((w.io))))->cb, &(((w.io)))->cb, (sizeof(((((w.io)))->cb)))));
      } while (0);
      do {
        ((w.io))->fd = ((verto_get_fd(ev)));
        ((w.io))->events = ((EV_NONE)) | EV__IOFDSET;
      } while (0);
    } while (0);
    k5ev_io_start(ctx, w.io);
  }
  break;
  case VERTO_EV_TYPE_TIMEOUT:
    interval = ((ev_tstamp)verto_get_interval(ev)) / __c_flt "1000.0";
  w.timer = malloc((sizeof(ev_timer)));
  if (w.timer) {
    do {
      do {
        ((ev_watcher *)(void *)((w.timer)))->active = ((ev_watcher *)(void *)((w.timer)))->pending = 0;
        ((ev_watcher *)(void *)(((w.timer))))->priority = (0);
        ((((w.timer)))->cb = (((void (*)(struct ev_loop *, struct ev_timer *, int))libev_callback)), memmove(&((ev_watcher *)(((w.timer))))->cb, &(((w.timer)))->cb, (sizeof(((((w.timer)))->cb)))));
      } while (0);
      do {
        ((ev_watcher_time *)((w.timer)))->at = ((interval));
        ((w.timer))->repeat = ((interval));
      } while (0);
    } while (0);
    k5ev_timer_start(ctx, w.timer);
  }
  break;
  case VERTO_EV_TYPE_IDLE:
    w.idle = malloc((sizeof(ev_idle)));
  if (w.idle) {
    do {
      do {
        ((ev_watcher *)(void *)((w.idle)))->active = ((ev_watcher *)(void *)((w.idle)))->pending = 0;
        ((ev_watcher *)(void *)(((w.idle))))->priority = (0);
        ((((w.idle)))->cb = (((void (*)(struct ev_loop *, struct ev_idle *, int))libev_callback)), memmove(&((ev_watcher *)(((w.idle))))->cb, &(((w.idle)))->cb, (sizeof(((((w.idle)))->cb)))));
      } while (0);
      ;
    } while (0);
    k5ev_idle_start(ctx, w.idle);
  }
  break;
  case VERTO_EV_TYPE_SIGNAL:
    w.signal = malloc((sizeof(ev_signal)));
  if (w.signal) {
    do {
      do {
        ((ev_watcher *)(void *)((w.signal)))->active = ((ev_watcher *)(void *)((w.signal)))->pending = 0;
        ((ev_watcher *)(void *)(((w.signal))))->priority = (0);
        ((((w.signal)))->cb = (((void (*)(struct ev_loop *, struct ev_signal *, int))libev_callback)), memmove(&((ev_watcher *)(((w.signal))))->cb, &(((w.signal)))->cb, (sizeof(((((w.signal)))->cb)))));
      } while (0);
      do {
        ((w.signal))->signum = ((verto_get_signal(ev)));
      } while (0);
    } while (0);
    k5ev_signal_start(ctx, w.signal);
  }
  break;
  case VERTO_EV_TYPE_CHILD:
    *flags &= ~VERTO_EV_FLAG_PERSIST;
  w.child = malloc((sizeof(ev_child)));
  if (w.child) {
    do {
      do {
        ((ev_watcher *)(void *)((w.child)))->active = ((ev_watcher *)(void *)((w.child)))->pending = 0;
        ((ev_watcher *)(void *)(((w.child))))->priority = (0);
        ((((w.child)))->cb = (((void (*)(struct ev_loop *, struct ev_child *, int))libev_callback)), memmove(&((ev_watcher *)(((w.child))))->cb, &(((w.child)))->cb, (sizeof(((((w.child)))->cb)))));
      } while (0);
      do {
        ((w.child))->pid = ((verto_get_proc(ev)));
        ((w.child))->flags = !!((0));
      } while (0);
    } while (0);
    k5ev_child_start(ctx, w.child);
  }
  break;
  default:
    break;
  }
  if (w.watcher) {
    w.watcher->data = (void *)ev;
    k5ev_ctx_set_flags(ctx, ev, w.watcher);
  }
  return w.watcher;
}

c_fn static void k5ev_ctx_del(verto_mod_ctx * ctx, const verto_ev * ev, verto_mod_ev * evpriv) {
  switch (verto_get_type(ev)) {
  case VERTO_EV_TYPE_IO:
    k5ev_io_stop(ctx, (ev_io *)evpriv);
  break;
  case VERTO_EV_TYPE_TIMEOUT:
    k5ev_timer_stop(ctx, (ev_timer *)evpriv);
  break;
  case VERTO_EV_TYPE_IDLE:
    k5ev_idle_stop(ctx, (ev_idle *)evpriv);
  break;
  case VERTO_EV_TYPE_SIGNAL:
    k5ev_signal_stop(ctx, (ev_signal *)evpriv);
  break;
  case VERTO_EV_TYPE_CHILD:
    k5ev_child_stop(ctx, (ev_child *)evpriv);
  break;
  default:
    break;
  }
  free(evpriv);
}

c_proto verto_ctx * verto_new_k5ev(void);

c_proto verto_ctx * verto_default_k5ev(void);

c_global static verto_ctx_funcs k5ev_funcs = {
  k5ev_ctx_new, k5ev_ctx_default, k5ev_ctx_free, k5ev_ctx_run, k5ev_ctx_run_once, k5ev_ctx_break, k5ev_ctx_reinitialize, k5ev_ctx_set_flags,
  k5ev_ctx_add, k5ev_ctx_del
};

c_global verto_module verto_module_table_k5ev = { 3, "k5ev", "NULL", VERTO_EV_TYPE_IO | VERTO_EV_TYPE_TIMEOUT | VERTO_EV_TYPE_IDLE | VERTO_EV_TYPE_SIGNAL | VERTO_EV_TYPE_CHILD, &k5ev_funcs };

c_fn verto_ctx * verto_new_k5ev(void) {
  return verto_convert_module(&verto_module_table_k5ev, 0, ((void *)0));
}

c_fn verto_ctx * verto_default_k5ev(void) {
  return verto_convert_module(&verto_module_table_k5ev, 1, ((void *)0));
}

c_tu_end sourceTU

end Krb5.UtilVerto.VertoK5ev
