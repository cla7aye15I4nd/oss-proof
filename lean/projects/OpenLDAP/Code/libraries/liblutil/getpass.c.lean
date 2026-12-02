import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Liblutil.Getpass

open C99

c_tu_begin sourceTU "libraries/liblutil/getpass.c"

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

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

c_global extern FILE * stdin;

c_global extern FILE * stderr;

c_pp "extern int fclose(FILE *) __attribute__((nonnull(1)));"
c_proto extern int fclose(FILE * __stream);

c_proto extern int fflush(FILE * __stream);

c_pp "extern FILE * fopen(const char *restrict, const char *restrict) __attribute__((malloc));"
c_proto extern FILE * fopen(const char * __filename, const char * __modes);

c_pp "extern void setbuf(FILE *restrict, char *restrict) __attribute__((nothrow, nonnull(1)));"
c_proto extern void setbuf(FILE * __stream, char * __buf);

c_pp "extern int fprintf(FILE *restrict, const char *restrict, ...) __attribute__((nonnull(1)));"
c_proto extern int fprintf(FILE * __stream, const char * __format, ...);

c_pp "extern int getc(FILE *) __attribute__((nonnull(1)));"
c_proto extern int getc(FILE * __stream);

c_pp "extern void perror(const char *) __attribute__((cold));"
c_proto extern void perror(const char * __s);

c_pp "extern int fileno(FILE *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int fileno(FILE * __stream);

c_typedef void (*__sighandler_t)(int);

c_typedef void (*lutil_sig_t)(int);

c_proto extern lutil_sig_t lutil_sigaction(int sig, lutil_sig_t func);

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

c_proto extern char * lutil_getpass(const char * getpass);

c_fn char * lutil_getpass(const char * prompt) {
  static char pbuf[512];
  FILE * fi;
  int c;
  unsigned int i;
  struct termios ttyb;
  tcflag_t flags;
  void (*sig)(int);
  if (prompt == ((void *)0))
    prompt = "Password: ";
  if ((fi = fopen("/dev/tty", "r")) == ((void *)0))
    fi = stdin;
  else
    setbuf(fi, (char *)((void *)0));
  if (fi != stdin) {
    if (tcgetattr((fileno(fi)), (&ttyb)) < 0)
      perror("GETATTR");
    sig = lutil_sigaction(2, ((__sighandler_t)1));
    flags = ((ttyb).c_lflag);
    ((ttyb).c_lflag = (flags & ~8));
    if (tcsetattr((fileno(fi)), 0, (&ttyb)) < 0)
      perror("SETATTR");
  }
  fprintf(stderr, "%s", prompt);
  fflush(stderr);
  i = 0;
  while ((c = getc(fi)) != (-1) && c != '\x0a' && c != '\x0d')
    if (i < ((sizeof((pbuf))) - 1))
      pbuf[i++] = c;
  if (fi != stdin) {
    fprintf(stderr, "\x0a");
    fflush(stderr);
    ((ttyb).c_lflag = (flags));
    if (tcsetattr((fileno(fi)), 0, (&ttyb)) < 0)
      perror("SETATTR");
    (void)lutil_sigaction(2, sig);
    (void)fclose(fi);
  }
  if (c == (-1))
    return (((void *)0));
  pbuf[i] = '\x00';
  return (pbuf);
}

c_tu_end sourceTU

end OpenLDAP.Liblutil.Getpass
