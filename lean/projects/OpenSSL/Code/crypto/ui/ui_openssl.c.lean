import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoUi.UiOpenssl

open C99

c_tu_begin sourceTU "crypto/ui/ui_openssl.c"


c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef unsigned int __uid_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_typedef int __pid_t;

c_typedef long __clock_t;

c_typedef int __sig_atomic_t;

c_typedef unsigned long size_t;

c_typedef struct {
  unsigned long __val[16];
} __sigset_t;

c_fwd struct _IO_FILE;

c_typedef struct _IO_FILE FILE;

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

c_global extern FILE * stdin;

c_global extern FILE * stderr;

c_pp "extern int fclose(FILE *) __attribute__((nonnull(1)));"
c_proto extern int fclose(FILE * __stream);

c_proto extern int fflush(FILE * __stream);

c_pp "extern FILE * fopen(const char *restrict, const char *restrict) __attribute__((malloc));"
c_proto extern FILE * fopen(const char * __filename, const char * __modes);

c_pp "extern int fprintf(FILE *restrict, const char *restrict, ...) __attribute__((nonnull(1)));"
c_proto extern int fprintf(FILE * __stream, const char * __format, ...);

c_pp "extern char * fgets(char *restrict, int, FILE *restrict) __attribute__((nonnull(3)));"
c_proto extern char * fgets(char * __s, int __n, FILE * __stream);

c_pp "extern int fputs(const char *restrict, FILE *restrict) __attribute__((nonnull(2)));"
c_proto extern int fputs(const char * __s, FILE * __stream);

c_pp "extern int feof(FILE *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int feof(FILE * __stream);

c_pp "extern int ferror(FILE *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int ferror(FILE * __stream);

c_pp "extern int fileno(FILE *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int fileno(FILE * __stream);

c_fwd struct ui_st;

c_typedef struct ui_st UI;

c_fwd struct ui_method_st;

c_typedef struct ui_method_st UI_METHOD;

c_fwd struct crypto_ex_data_st;

c_typedef struct crypto_ex_data_st CRYPTO_EX_DATA;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_typedef void CRYPTO_RWLOCK;

c_proto int CRYPTO_THREAD_write_lock(CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_THREAD_unlock(CRYPTO_RWLOCK * lock);

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

c_fwd struct ui_string_st;

c_typedef struct ui_string_st UI_STRING;

c_fwd struct stack_st_UI_STRING;

c_enum UI_string_types {
  UIT_NONE = 0,
  UIT_PROMPT,
  UIT_VERIFY,
  UIT_BOOLEAN,
  UIT_INFO,
  UIT_ERROR
};

c_proto enum UI_string_types UI_get_string_type(UI_STRING * uis);

c_proto int UI_get_input_flags(UI_STRING * uis);

c_proto const char * UI_get0_output_string(UI_STRING * uis);

c_proto const char * UI_get0_action_string(UI_STRING * uis);

c_proto const char * UI_get0_result_string(UI_STRING * uis);

c_proto const char * UI_get0_test_string(UI_STRING * uis);

c_proto int UI_set_result(UI * ui, UI_STRING * uis, const char * result);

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

c_struct ui_method_st {
  char * name;
  int (*ui_open_session)(UI *);
  int (*ui_write_string)(UI *, UI_STRING *);
  int (*ui_flush)(UI *);
  int (*ui_read_string)(UI *, UI_STRING *);
  int (*ui_close_session)(UI *);
  void * (*ui_duplicate_data)(UI *, void *);
  void (*ui_destroy_data)(UI *, void *);
  char * (*ui_construct_prompt)(UI *, const char *, const char *);
  CRYPTO_EX_DATA ex_data;
};

c_struct ui_string_st {
  enum UI_string_types type;
  const char * out_string;
  int input_flags;
  char * result_buf;
  size_t result_len;
  union {
    struct {
      int result_minsize;
      int result_maxsize;
      const char * test_buf;
    } string_data;
    struct {
      const char * action_desc;
      const char * ok_chars;
      const char * cancel_chars;
    } boolean_data;
  } _;
  int flags;
};

c_struct ui_st {
  const UI_METHOD * meth;
  struct stack_st_UI_STRING * strings;
  void * user_data;
  CRYPTO_EX_DATA ex_data;
  int flags;
  CRYPTO_RWLOCK * lock;
};

c_typedef unsigned char cc_t;

c_typedef unsigned int speed_t;

c_typedef unsigned int tcflag_t;

c_struct termios {
  tcflag_t c_iflag;
  tcflag_t c_oflag;
  tcflag_t c_cflag;
  tcflag_t c_lflag;
  cc_t c_line;
  cc_t c_cc[32];
  union {
    speed_t __ispeed;
    speed_t c_ispeed;
  } ;
  union {
    speed_t __ospeed;
    speed_t c_ospeed;
  } ;
};

c_pp "extern int tcgetattr(int, struct termios *) __attribute__((nothrow));"
c_proto extern int tcgetattr(int __fd, struct termios * __termios_p);

c_pp "extern int tcsetattr(int, int, const struct termios *) __attribute__((nothrow));"
c_proto extern int tcsetattr(int __fd, int __optional_actions, const struct termios * __termios_p);

c_global static struct sigaction savsig[32];

c_global static struct termios tty_orig;

c_global static struct termios tty_new;

c_global static FILE * tty_in;

c_global static FILE * tty_out;

c_global static int is_a_tty;

c_proto static int read_till_nl(FILE * arg0);

c_proto static void recsig(int arg0);

c_proto static void pushsig(void);

c_proto static void popsig(void);

c_proto static int read_string_inner(UI * ui, UI_STRING * uis, int echo, int strip_nl);

c_proto static int read_string(UI * ui, UI_STRING * uis);

c_proto static int write_string(UI * ui, UI_STRING * uis);

c_proto static int open_console(UI * ui);

c_proto static int echo_console(UI * ui);

c_proto static int noecho_console(UI * ui);

c_proto static int close_console(UI * ui);

c_fn static int write_string(UI * ui, UI_STRING * uis) {
  switch (UI_get_string_type(uis)) {
  case UIT_ERROR:
  case UIT_INFO:
    fputs(UI_get0_output_string(uis), tty_out);
  fflush(tty_out);
  break;
  case UIT_NONE:
  case UIT_PROMPT:
  case UIT_VERIFY:
  case UIT_BOOLEAN:
    break;
  }
  return 1;
}

c_fn static int read_string(UI * ui, UI_STRING * uis) {
  int ok = 0;
  switch (UI_get_string_type(uis)) {
  case UIT_BOOLEAN:
    fputs(UI_get0_output_string(uis), tty_out);
  fputs(UI_get0_action_string(uis), tty_out);
  fflush(tty_out);
  return read_string_inner(ui, uis, UI_get_input_flags(uis) & 1, 0);
  case UIT_PROMPT:
    fputs(UI_get0_output_string(uis), tty_out);
  fflush(tty_out);
  return read_string_inner(ui, uis, UI_get_input_flags(uis) & 1, 1);
  case UIT_VERIFY:
    fprintf(tty_out, "Verifying - %s", UI_get0_output_string(uis));
  fflush(tty_out);
  if ((ok = read_string_inner(ui, uis, UI_get_input_flags(uis) & 1, 1)) <= 0)
    return ok;
  if (strcmp(UI_get0_result_string(uis), UI_get0_test_string(uis)) != 0) {
    fprintf(tty_out, "Verify failure\x0a");
    fflush(tty_out);
    return 0;
  }
  break;
  case UIT_NONE:
  case UIT_INFO:
  case UIT_ERROR:
    break;
  }
  return 1;
}

c_fn static int read_till_nl(FILE * in) {
  char buf[5];
  do {
    if (!fgets(buf, 4, in))
      return 0;
  } while (strchr(buf, '\x0a') == ((void *)0));
  return 1;
}

c_global static volatile sig_atomic_t intr_signal;

c_fn static int read_string_inner(UI * ui, UI_STRING * uis, int echo, int strip_nl) {
  static int ps;
  int ok;
  char result[8192];
  int maxsize = 8192 - 1;
  char * p = ((void *)0);
  int echo_eol = !echo;
  intr_signal = 0;
  ok = 0;
  ps = 0;
  pushsig();
  ps = 1;
  if (!echo && !noecho_console(ui))
    goto error;
  ps = 2;
  result[0] = '\x00';
  p = fgets(result, maxsize, tty_in);
  if (p == ((void *)0))
    goto error;
  if (feof(tty_in))
    goto error;
  if (ferror(tty_in))
    goto error;
  if ((p = (char *)strchr(result, '\x0a')) != ((void *)0)) {
    if (strip_nl)
      *p = '\x00';
  } else
    if (!read_till_nl(tty_in))
      goto error;
  if (UI_set_result(ui, uis, result) >= 0)
    ok = 1;
  error:
  if (intr_signal == 2)
    ok = -1;
  if (echo_eol)
    fprintf(tty_out, "\x0a");
  if (ps >= 2 && !echo && !echo_console(ui))
    ok = 0;
  if (ps >= 1)
    popsig();
  OPENSSL_cleanse(result, 8192);
  return ok;
}

c_fn static int open_console(UI * ui) {
  if (!CRYPTO_THREAD_write_lock(ui->lock))
    return 0;
  is_a_tty = 1;
  if ((tty_in = fopen("/dev/tty", "r")) == ((void *)0))
    tty_in = stdin;
  if ((tty_out = fopen("/dev/tty", "w")) == ((void *)0))
    tty_out = stderr;
  if (tcgetattr(fileno(tty_in), &tty_orig) == -1) {
    if ((*__errno_location()) == 25)
      is_a_tty = 0;
    else
      if ((*__errno_location()) == 22)
        is_a_tty = 0;
      else
        if ((*__errno_location()) == 6)
          is_a_tty = 0;
        else
          if ((*__errno_location()) == 5)
            is_a_tty = 0;
          else
            if ((*__errno_location()) == 1)
              is_a_tty = 0;
            else
              if ((*__errno_location()) == 19)
                is_a_tty = 0;
              else {
                (ERR_new(), ERR_set_debug("crypto/ui/ui_openssl.c", 446, __func__), ERR_set_error)(40, 108, "errno=%d", (*__errno_location()));
                return 0;
              }
  }
  return 1;
}

c_fn static int noecho_console(UI * ui) {
  memcpy(&(tty_new), &(tty_orig), (sizeof((tty_orig))));
  tty_new.c_lflag &= ~8;
  if (is_a_tty && (tcsetattr(fileno(tty_in), 0, &tty_new) == -1))
    return 0;
  return 1;
}

c_fn static int echo_console(UI * ui) {
  memcpy(&(tty_new), &(tty_orig), (sizeof((tty_orig))));
  if (is_a_tty && (tcsetattr(fileno(tty_in), 0, &tty_new) == -1))
    return 0;
  return 1;
}

c_fn static int close_console(UI * ui) {
  int ret = 1;
  if (tty_in != stdin)
    fclose(tty_in);
  if (tty_out != stderr)
    fclose(tty_out);
  CRYPTO_THREAD_unlock(ui->lock);
  return ret;
}

c_fn static void pushsig(void) {
  int i;
  struct sigaction sa;
  memset(&sa, 0, (sizeof((sa))));
  sa.__sigaction_handler.sa_handler = recsig;
  for (i = 1; i < 32; i++) {
    if (i == 10)
      continue;
    if (i == 12)
      continue;
    if (i == 9)
      continue;
    sigaction(i, &sa, &savsig[i]);
  }
  signal(28, ((__sighandler_t)0));
}

c_fn static void popsig(void) {
  int i;
  for (i = 1; i < 32; i++) {
    if (i == 10)
      continue;
    if (i == 12)
      continue;
    sigaction(i, &savsig[i], ((void *)0));
  }
}

c_fn static void recsig(int i) {
  intr_signal = i;
}

c_global static UI_METHOD ui_openssl = { "OpenSSL default user interface", open_console, write_string, ((void *)0), read_string, close_console, ((void *)0) };

c_fn UI_METHOD * UI_OpenSSL(void) {
  return &ui_openssl;
}

c_global static const UI_METHOD * default_UI_meth = &ui_openssl;

c_fn void UI_set_default_method(const UI_METHOD * meth) {
  default_UI_meth = meth;
}

c_fn const UI_METHOD * UI_get_default_method(void) {
  return default_UI_meth;
}

c_tu_end sourceTU

end OpenSSL.CryptoUi.UiOpenssl
