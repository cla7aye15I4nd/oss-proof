import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Liblutil.Meter

open C99

c_tu_begin sourceTU "libraries/liblutil/meter.c"


c_typedef unsigned long size_t;

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_typedef long __time_t;

c_typedef long __suseconds_t;

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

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

c_pp "extern int fputs(const char *restrict, FILE *restrict) __attribute__((nonnull(2)));"
c_proto extern int fputs(const char * __s, FILE * __stream);

c_typedef __time_t time_t;

c_struct timeval {
  __time_t tv_sec;
  __suseconds_t tv_usec;
};

c_pp "extern void * calloc(size_t, size_t) __attribute__((nothrow, malloc));"
c_proto extern void * calloc(size_t __nmemb, size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_pp "extern int gettimeofday(struct timeval *restrict, void *restrict) __attribute__((nothrow, nonnull(1)));"
c_proto extern int gettimeofday(struct timeval * __tv, void * __tz);

c_typedef struct {
  int (*display_open)(void * *);
  int (*display_update)(void * *, double, time_t, time_t, double);
  int (*display_close)(void * *);
} lutil_meter_display_t;

c_typedef struct {
  int (*estimator_open)(void * *);
  int (*estimator_update)(void * *, double, double, time_t *);
  int (*estimator_close)(void * *);
} lutil_meter_estimator_t;

c_typedef struct {
  const lutil_meter_display_t * display;
  void * display_data;
  const lutil_meter_estimator_t * estimator;
  void * estimator_data;
  double start_time;
  double last_update;
  size_t goal_value;
  size_t last_position;
} lutil_meter_t;

c_global extern const lutil_meter_display_t lutil_meter_text_display;

c_global extern const lutil_meter_estimator_t lutil_meter_linear_estimator;

c_proto extern int lutil_meter_open(lutil_meter_t * lutil_meter, const lutil_meter_display_t * display, const lutil_meter_estimator_t * estimator, size_t goal_value);

c_proto extern int lutil_meter_update(lutil_meter_t * lutil_meter, size_t position, int force);

c_proto extern int lutil_meter_close(lutil_meter_t * lutil_meter);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern char * strcpy(char *restrict, const char *restrict) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern char * strcpy(char * __dest, const char * __src);

c_fn int lutil_time_string(char * dest, int duration, int max_terms) {
  static const int time_div[7] = { 31556952, 604800, 86400, 3600, 60, 1, 0 };
  const int * time_divp = time_div;
  static const char * time_name_ch = "ywdhms";
  const char * time_name_chp = time_name_ch;
  int term_count = 0;
  char * buf = dest;
  int time_quot;
  ((void)(sizeof(((max_terms >= 2) ? 1 : 0))), __c_stmt_expr({ if (max_terms >= 2) { } else __assert_fail("max_terms >= 2", "meter.c", 47, __PRETTY_FUNCTION__); }));
  if (duration < 0) {
    *dest = '\x00';
    return 1;
  }
  if (duration == 0) {
    strcpy(dest, "none");
    return 0;
  }
  while (term_count < max_terms && duration > 0) {
    if (duration > *time_divp) {
      time_quot = duration / *time_divp;
      duration %= *time_divp;
      if (time_quot > 99) {
        return 1;
      } else {
        *(buf++) = time_quot / 10 + '0';
        *(buf++) = time_quot % 10 + '0';
        *(buf++) = *time_name_chp;
        ++term_count;
      }
    }
    if (*(++time_divp) == 0)
      duration = 0;
    ++time_name_chp;
  }
  *buf = '\x00';
  return 0;
}

c_fn int lutil_get_now(double * now) {
  struct timeval tv;
  ((void)(sizeof(((now) ? 1 : 0))), __c_stmt_expr({ if (now) { } else __assert_fail("now", "meter.c", 83, __PRETTY_FUNCTION__); }));
  gettimeofday(&tv, ((void *)0));
  *now = ((double)tv.tv_sec) + (((double)tv.tv_usec) / __c_flt "1.0E+6");
  return 0;
}

c_fn int lutil_meter_open(lutil_meter_t * meter, const lutil_meter_display_t * display, const lutil_meter_estimator_t * estimator, size_t goal_value) {
  int rc;
  ((void)(sizeof(((meter != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (meter != ((void *)0)) { } else __assert_fail("meter != NULL", "meter.c", 106, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((display != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (display != ((void *)0)) { } else __assert_fail("display != NULL", "meter.c", 107, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((estimator != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (estimator != ((void *)0)) { } else __assert_fail("estimator != NULL", "meter.c", 108, __PRETTY_FUNCTION__); }));
  if (goal_value < 1)
    return -1;
  memset((void *)meter, 0, (sizeof(lutil_meter_t)));
  meter->display = display;
  meter->estimator = estimator;
  lutil_get_now(&meter->start_time);
  meter->last_update = meter->start_time;
  meter->goal_value = goal_value;
  meter->last_position = 0;
  rc = meter->display->display_open(&meter->display_data);
  if (rc != 0)
    return rc;
  rc = meter->estimator->estimator_open(&meter->estimator_data);
  if (rc != 0) {
    meter->display->display_close(&meter->display_data);
    return rc;
  }
  return 0;
}

c_fn int lutil_meter_update(lutil_meter_t * meter, size_t position, int force) {
  static const double display_rate = __c_flt "0.5";
  double frac;
  double cycle_length;
  double speed;
  double now;
  time_t remaining_time;
  time_t elapsed;
  int rc;
  ((void)(sizeof(((meter != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (meter != ((void *)0)) { } else __assert_fail("meter != NULL", "meter.c", 143, __PRETTY_FUNCTION__); }));
  lutil_get_now(&now);
  if (!force && now - meter->last_update < display_rate)
    return 0;
  frac = ((double)position) / ((double)meter->goal_value);
  elapsed = now - meter->start_time;
  if (frac <= __c_flt "0.0" || elapsed == 0)
    return 0;
  if (frac >= __c_flt "1.0") {
    rc = meter->display->display_update(&meter->display_data, __c_flt "1.0", 0, (time_t)elapsed, ((double)position) / elapsed);
  } else {
    rc = meter->estimator->estimator_update(&meter->estimator_data, meter->start_time, frac, &remaining_time);
    if (rc == 0) {
      cycle_length = now - meter->last_update;
      speed = cycle_length > __c_flt "0.0" ? ((double)(position - meter->last_position)) / cycle_length : __c_flt "0.0";
      rc = meter->display->display_update(&meter->display_data, frac, remaining_time, (time_t)elapsed, speed);
      if (rc == 0) {
        meter->last_update = now;
        meter->last_position = position;
      }
    }
  }
  return rc;
}

c_fn int lutil_meter_close(lutil_meter_t * meter) {
  meter->estimator->estimator_close(&meter->estimator_data);
  meter->display->display_close(&meter->display_data);
  return 0;
}

c_typedef struct {
  int buffer_length;
  char * buffer;
  int need_eol;
  int phase;
  FILE * output;
} text_display_state_t;

c_fn static int text_open(void * * display_datap) {
  static const int default_buffer_length = 81;
  text_display_state_t * data;
  ((void)(sizeof(((display_datap != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (display_datap != ((void *)0)) { } else __assert_fail("display_datap != NULL", "meter.c", 211, __PRETTY_FUNCTION__); }));
  data = calloc(1, (sizeof(text_display_state_t)));
  ((void)(sizeof(((data != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (data != ((void *)0)) { } else __assert_fail("data != NULL", "meter.c", 213, __PRETTY_FUNCTION__); }));
  data->buffer_length = default_buffer_length;
  data->buffer = calloc(1, default_buffer_length);
  ((void)(sizeof(((data->buffer != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (data->buffer != ((void *)0)) { } else __assert_fail("data->buffer != NULL", "meter.c", 216, __PRETTY_FUNCTION__); }));
  data->output = stderr;
  *display_datap = data;
  return 0;
}

c_fn static int text_update(void * * display_datap, double frac, time_t remaining_time, time_t elapsed, double byte_rate) {
  text_display_state_t * data;
  char * buf;
  char * buf_end;
  ((void)(sizeof(((display_datap != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (display_datap != ((void *)0)) { } else __assert_fail("display_datap != NULL", "meter.c", 233, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((*display_datap != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (*display_datap != ((void *)0)) { } else __assert_fail("*display_datap != NULL", "meter.c", 234, __PRETTY_FUNCTION__); }));
  data = (text_display_state_t *)*display_datap;
  if (data->output == ((void *)0))
    return 1;
  buf = data->buffer;
  buf_end = buf + data->buffer_length - 1;
  {
    static const int phase_mod = 8;
    static const char phase_char[9] = "_.-*\"*-.";
    *buf++ = phase_char[data->phase % phase_mod];
    data->phase++;
  }
  {
    static const int bar_length = 20;
    static const double bar_lengthd = __c_flt "20.0";
    static const char fill_char = '#';
    static const char blank_char = ' ';
    char * bar_end = buf + bar_length;
    char * bar_pos = frac < __c_flt "0.0" ? buf : frac < __c_flt "1.0" ? buf + (int)(bar_lengthd * frac) : bar_end;
    ((void)(sizeof((((buf_end - buf) > bar_length) ? 1 : 0))), __c_stmt_expr({ if ((buf_end - buf) > bar_length) { } else __assert_fail("(buf_end - buf) > bar_length", "meter.c", 265, __PRETTY_FUNCTION__); }));
    while (buf < bar_end) {
      *buf = buf < bar_pos ? fill_char : blank_char;
      ++buf;
    }
  }
  {
    (void)snprintf(buf, buf_end - buf, "%7.2f%%", __c_flt "100.0" * frac);
    buf += 8;
  }
  {
    char time_buffer[19];
    int rc;
    rc = lutil_time_string(time_buffer, remaining_time, 2);
    if (rc == 0)
      snprintf(buf, buf_end - buf, " eta %6s", time_buffer);
    buf += 5 + 6;
    rc = lutil_time_string(time_buffer, elapsed, 5);
    if (rc == 0)
      snprintf(buf, buf_end - buf, " elapsed %15s", time_buffer);
    buf += 9 + 15;
  }
  {
    static const char prefixes[10] = " kMGTPEZY";
    const char * prefix_chp = prefixes;
    while (*prefix_chp && byte_rate >= __c_flt "1024.0") {
      byte_rate /= __c_flt "1024.0";
      ++prefix_chp;
    }
    if (byte_rate >= __c_flt "1024.0") {
      snprintf(buf, buf_end - buf, " fast!");
      buf += 6;
    } else {
      snprintf(buf, buf_end - buf, " spd %5.1f %c/s", byte_rate, *prefix_chp);
      buf += 5 + 6 + 4;
    }
  }
  (void)fprintf(data->output, "\x0d%-79s", data->buffer);
  data->need_eol = 1;
  return 0;
}

c_fn static int text_close(void * * display_datap) {
  text_display_state_t * data;
  if (display_datap) {
    if (*display_datap) {
      data = (text_display_state_t *)*display_datap;
      if (data->output && data->need_eol)
        fputs("\x0a", data->output);
      if (data->buffer)
        free(data->buffer);
      free(data);
    }
    *display_datap = ((void *)0);
  }
  return 0;
}

c_fn static int null_open_close(void * * datap) {
  ((void)(sizeof(((datap) ? 1 : 0))), __c_stmt_expr({ if (datap) { } else __assert_fail("datap", "meter.c", 343, __PRETTY_FUNCTION__); }));
  *datap = ((void *)0);
  return 0;
}

c_fn static int linear_update(void * * estimator_datap, double start, double frac, time_t * remaining) {
  double now;
  double elapsed;
  ((void)(sizeof(((estimator_datap != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (estimator_datap != ((void *)0)) { } else __assert_fail("estimator_datap != NULL", "meter.c", 358, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((*estimator_datap == ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (*estimator_datap == ((void *)0)) { } else __assert_fail("*estimator_datap == NULL", "meter.c", 359, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((start > __c_flt "0.0") ? 1 : 0))), __c_stmt_expr({ if (start > __c_flt "0.0") { } else __assert_fail("start > 0.0", "meter.c", 360, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((frac >= __c_flt "0.0") ? 1 : 0))), __c_stmt_expr({ if (frac >= __c_flt "0.0") { } else __assert_fail("frac >= 0.0", "meter.c", 361, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((frac <= __c_flt "1.0") ? 1 : 0))), __c_stmt_expr({ if (frac <= __c_flt "1.0") { } else __assert_fail("frac <= 1.0", "meter.c", 362, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((remaining != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (remaining != ((void *)0)) { } else __assert_fail("remaining != NULL", "meter.c", 363, __PRETTY_FUNCTION__); }));
  lutil_get_now(&now);
  elapsed = now - start;
  ((void)(sizeof(((elapsed >= __c_flt "0.0") ? 1 : 0))), __c_stmt_expr({ if (elapsed >= __c_flt "0.0") { } else __assert_fail("elapsed >= 0.0", "meter.c", 367, __PRETTY_FUNCTION__); }));
  if (frac == __c_flt "0.0") {
    return 1;
  } else
    if (frac >= __c_flt "1.0") {
      *remaining = 0;
      return 0;
    } else {
      *remaining = (time_t)(elapsed / frac - elapsed + __c_flt "0.5");
      return 0;
    }
}

c_global const lutil_meter_display_t lutil_meter_text_display = { text_open, text_update, text_close };

c_global const lutil_meter_estimator_t lutil_meter_linear_estimator = { null_open_close, linear_update, null_open_close };

c_tu_end sourceTU

end OpenLDAP.Liblutil.Meter
