import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Liblutil.Signal

open C99

c_tu_begin sourceTU "libraries/liblutil/signal.c"


c_typedef unsigned long size_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned int __uid_t;

c_typedef int __pid_t;

c_typedef long __clock_t;

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_typedef struct {
  unsigned long __val[16];
} __sigset_t;

c_typedef __sigset_t sigset_t;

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

c_struct sigaction {
  union {
    __sighandler_t sa_handler;
    void (*sa_sigaction)(int, siginfo_t *, void *);
  } __sigaction_handler;
  __sigset_t sa_mask;
  int sa_flags;
  void (*sa_restorer)(void);
};

c_pp "extern int sigaction(int, const struct sigaction *restrict, struct sigaction *restrict) __attribute__((nothrow));"
c_proto extern int sigaction(int __sig, const struct sigaction * __act, struct sigaction * __oact);

c_typedef void (*lutil_sig_t)(int);

c_proto extern lutil_sig_t lutil_sigaction(int sig, lutil_sig_t func);

c_fn lutil_sig_t lutil_sigaction(int sig, lutil_sig_t func) {
  struct sigaction action;
  struct sigaction oaction;
  memset(&action, '\x00', (sizeof((action))));
  action.__sigaction_handler.sa_handler = func;
  sigemptyset(&action.sa_mask);
  action.sa_flags |= 268435456;
  if (sigaction(sig, &action, &oaction) != 0) {
    return ((void *)0);
  }
  return oaction.__sigaction_handler.sa_handler;
}

c_tu_end sourceTU

end OpenLDAP.Liblutil.Signal
