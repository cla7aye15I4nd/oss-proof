import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.SslQuic.Qlog

open C99

c_tu_begin sourceTU "ssl/quic/qlog.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_typedef int __pid_t;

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

c_pp "extern int snprintf(char *restrict, size_t, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int snprintf(char * __s, size_t __maxlen, const char * __format, ...);

c_typedef __int64_t int64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_proto const char * OpenSSL_version(int type);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto BIO * BIO_new_file(const char * filename, const char * mode);

c_proto BIO * BIO_new_fp(FILE * stream, int close_flag);

c_proto void BIO_free_all(BIO * a);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_struct quic_conn_id_st {
  unsigned char id_len;
  unsigned char id[20];
};

c_typedef struct quic_conn_id_st QUIC_CONN_ID;

c_pp "extern __pid_t getpid(void) __attribute__((nothrow));"
c_proto extern __pid_t getpid(void);

c_typedef struct {
  uint64_t t;
} OSSL_TIME;

c_pp "__attribute__((unused))"
c_fn static inline uint64_t safe_sub_time(uint64_t a, uint64_t b, int * err) {
  if (b > a)
    *err |= 1;
  return a - b;
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_TIME ossl_ticks2time(uint64_t ticks) {
  OSSL_TIME r;
  r.t = ticks;
  return r;
}

c_pp "__attribute__((unused))"
c_fn static inline uint64_t ossl_time2ticks(OSSL_TIME t) {
  return t.t;
}

c_proto OSSL_TIME ossl_time_now(void);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_TIME ossl_time_zero(void) {
  return ossl_ticks2time(0);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_TIME ossl_time_subtract(OSSL_TIME a, OSSL_TIME b) {
  OSSL_TIME r;
  int err = 0;
  r.t = safe_sub_time(a.t, b.t, &err);
  return err ? ossl_time_zero() : r;
}

c_fwd struct qlog_st;

c_typedef struct qlog_st QLOG;

c_enum {
  QLOG_EVENT_TYPE_NONE,
  QLOG_EVENT_TYPE_connectivity_connection_started,
  QLOG_EVENT_TYPE_connectivity_connection_state_updated,
  QLOG_EVENT_TYPE_connectivity_connection_closed,
  QLOG_EVENT_TYPE_transport_parameters_set,
  QLOG_EVENT_TYPE_transport_packet_sent,
  QLOG_EVENT_TYPE_transport_packet_received,
  QLOG_EVENT_TYPE_recovery_packet_lost,
  QLOG_EVENT_TYPE_NUM
};

c_struct qlog_trace_info_st {
  QUIC_CONN_ID odcid;
  const char * title;
  const char * description;
  const char * group_id;
  int is_server;
  OSSL_TIME (*now_cb)(void *);
  void * now_cb_arg;
  uint64_t override_process_id;
  const char * override_impl_name;
};

c_typedef struct qlog_trace_info_st QLOG_TRACE_INFO;

c_proto QLOG * ossl_qlog_new(const QLOG_TRACE_INFO * info);

c_proto void ossl_qlog_free(QLOG * qlog);

c_proto int ossl_qlog_set_filter(QLOG * qlog, const char * filter);

c_proto int ossl_qlog_set_sink_bio(QLOG * qlog, BIO * bio);

c_proto int ossl_qlog_set_sink_filename(QLOG * qlog, const char * filename);

c_proto int ossl_qlog_flush(QLOG * qlog);

c_proto int ossl_qlog_enabled(QLOG * qlog, uint32_t event_type);

c_struct json_write_buf {
  BIO * bio;
  char * buf;
  size_t alloc;
  size_t cur;
};

c_struct ossl_json_enc_st {
  uint32_t flags;
  unsigned char error;
  unsigned char stack_end_bit;
  unsigned char state;
  unsigned char * stack;
  unsigned char defer_indent;
  unsigned char stack_small[16];
  struct json_write_buf wbuf;
  size_t stack_end_byte;
  size_t stack_bytes;
};

c_typedef struct ossl_json_enc_st OSSL_JSON_ENC;

c_proto int ossl_json_init(OSSL_JSON_ENC * json, BIO * bio, uint32_t flags);

c_proto int ossl_json_flush(OSSL_JSON_ENC * json);

c_proto int ossl_json_flush_cleanup(OSSL_JSON_ENC * json);

c_proto int ossl_json_set0_sink(OSSL_JSON_ENC * json, BIO * bio);

c_proto void ossl_json_object_begin(OSSL_JSON_ENC * json);

c_proto void ossl_json_object_end(OSSL_JSON_ENC * json);

c_proto void ossl_json_array_begin(OSSL_JSON_ENC * json);

c_proto void ossl_json_array_end(OSSL_JSON_ENC * json);

c_proto void ossl_json_key(OSSL_JSON_ENC * json, const char * key);

c_proto void ossl_json_bool(OSSL_JSON_ENC * json, _Bool value);

c_proto void ossl_json_u64(OSSL_JSON_ENC * json, uint64_t value);

c_proto void ossl_json_i64(OSSL_JSON_ENC * json, int64_t value);

c_proto void ossl_json_str(OSSL_JSON_ENC * json, const char * str);

c_proto void ossl_json_str_len(OSSL_JSON_ENC * json, const char * str, size_t str_len);

c_proto void ossl_json_str_hex(OSSL_JSON_ENC * json, const void * data, size_t data_len);

c_proto int ossl_ctype_check(int c, unsigned int mask);

c_proto int ossl_isdigit(int c);

c_fn static inline int ossl_ends_with_dirsep(const char * path) {
  if (*path != '\x00')
    path += strlen(path) - 1;
  return *path == '/';
}

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto char * ossl_safe_getenv(const char * name);

c_proto int ossl_asprintf(char * * str, const char * format, ...);

c_fn static inline size_t to_hex(char * buf, uint8_t n, const char * hexdig) {
  *buf++ = hexdig[(n >> 4) & 15];
  *buf = hexdig[n & 15];
  return 2;
}

c_fn static inline size_t ossl_to_lowerhex(char * buf, uint8_t n) {
  static const char hexdig[17] = "0123456789abcdef";
  return to_hex(buf, n, hexdig);
}

c_pp "__attribute__((unused))"
c_fn static inline int bit_get(const size_t * p, uint32_t bit_no) {
  return p[bit_no / ((sizeof(size_t)) * 8)] & (((size_t)1) << (bit_no % ((sizeof(size_t)) * 8)));
}

c_pp "__attribute__((unused))"
c_fn static inline void bit_set(size_t * p, uint32_t bit_no, int enable) {
  size_t mask = (((size_t)1) << (bit_no % ((sizeof(size_t)) * 8)));
  if (enable)
    p[bit_no / ((sizeof(size_t)) * 8)] |= mask;
  else
    p[bit_no / ((sizeof(size_t)) * 8)] &= ~mask;
}

c_struct qlog_st {
  QLOG_TRACE_INFO info;
  BIO * bio;
  size_t enabled[1];
  uint32_t event_type;
  const char * event_cat;
  const char * event_name;
  const char * event_combined_name;
  OSSL_TIME event_time;
  OSSL_TIME prev_event_time;
  OSSL_JSON_ENC json;
  int header_done;
  int first_event_done;
};

c_fn static OSSL_TIME default_now(void * arg) {
  return ossl_time_now();
}

c_fn QLOG * ossl_qlog_new(const QLOG_TRACE_INFO * info) {
  QLOG * qlog = CRYPTO_zalloc((sizeof(QLOG)), "ssl/quic/qlog.c", 60);
  if (qlog == ((void *)0))
    return ((void *)0);
  qlog->info.odcid = info->odcid;
  qlog->info.is_server = info->is_server;
  qlog->info.now_cb = info->now_cb;
  qlog->info.now_cb_arg = info->now_cb_arg;
  qlog->info.override_process_id = info->override_process_id;
  if (info->title != ((void *)0) && (qlog->info.title = CRYPTO_strdup(info->title, "ssl/quic/qlog.c", 72)) == ((void *)0))
    goto err;
  if (info->description != ((void *)0) && (qlog->info.description = CRYPTO_strdup(info->description, "ssl/quic/qlog.c", 76)) == ((void *)0))
    goto err;
  if (info->group_id != ((void *)0) && (qlog->info.group_id = CRYPTO_strdup(info->group_id, "ssl/quic/qlog.c", 80)) == ((void *)0))
    goto err;
  if (info->override_impl_name != ((void *)0) && (qlog->info.override_impl_name = CRYPTO_strdup(info->override_impl_name, "ssl/quic/qlog.c", 85)) == ((void *)0))
    goto err;
  if (!ossl_json_init(&qlog->json, ((void *)0), (1U << 2) | (1U << 0)))
    goto err;
  if (qlog->info.now_cb == ((void *)0))
    qlog->info.now_cb = default_now;
  return qlog;
  err:
  if (qlog != ((void *)0)) {
    CRYPTO_free((char *)qlog->info.title, "ssl/quic/qlog.c", 100);
    CRYPTO_free((char *)qlog->info.description, "ssl/quic/qlog.c", 101);
    CRYPTO_free((char *)qlog->info.group_id, "ssl/quic/qlog.c", 102);
    CRYPTO_free((char *)qlog->info.override_impl_name, "ssl/quic/qlog.c", 103);
    CRYPTO_free(qlog, "ssl/quic/qlog.c", 104);
  }
  return ((void *)0);
}

c_fn static const char * ossl_dirsep_string(const char * path) {
  if (ossl_ends_with_dirsep(path))
    return "";
  return "/";
}

c_fn QLOG * ossl_qlog_new_from_env(const QLOG_TRACE_INFO * info) {
  QLOG * qlog = ((void *)0);
  const char * qlogdir = ossl_safe_getenv("QLOGDIR");
  const char * qfilter = ossl_safe_getenv("OSSL_QFILTER");
  char cid_hex[41];
  char * filename = ((void *)0);
  size_t i;
  size_t hexlen = 0;
  if (info == ((void *)0) || qlogdir == ((void *)0) || qlogdir[0] == '\x00')
    return ((void *)0);
  if (!__builtin_expect(!!((info->odcid.id_len <= 20) != 0), 1)) {
    (ERR_new(), ERR_set_debug("ssl/quic/qlog.c", 135, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  for (i = 0; i < info->odcid.id_len; ++i)
    hexlen += ossl_to_lowerhex(cid_hex + hexlen, info->odcid.id[i]);
  cid_hex[hexlen] = '\x00';
  if (ossl_asprintf(&filename, "%s%s%s_%s.sqlog", qlogdir, ossl_dirsep_string(qlogdir), cid_hex, info->is_server ? "server" : "client") < 0)
    return ((void *)0);
  qlog = ossl_qlog_new(info);
  if (qlog == ((void *)0))
    goto err;
  if (!ossl_qlog_set_sink_filename(qlog, filename))
    goto err;
  if (qfilter == ((void *)0) || qfilter[0] == '\x00')
    qfilter = "*";
  if (!ossl_qlog_set_filter(qlog, qfilter))
    goto err;
  CRYPTO_free(filename, "ssl/quic/qlog.c", 162);
  return qlog;
  err:
  CRYPTO_free(filename, "ssl/quic/qlog.c", 166);
  ossl_qlog_free(qlog);
  return ((void *)0);
}

c_fn void ossl_qlog_free(QLOG * qlog) {
  if (qlog == ((void *)0))
    return;
  ossl_json_flush_cleanup(&qlog->json);
  BIO_free_all(qlog->bio);
  CRYPTO_free((char *)qlog->info.title, "ssl/quic/qlog.c", 178);
  CRYPTO_free((char *)qlog->info.description, "ssl/quic/qlog.c", 179);
  CRYPTO_free((char *)qlog->info.group_id, "ssl/quic/qlog.c", 180);
  CRYPTO_free((char *)qlog->info.override_impl_name, "ssl/quic/qlog.c", 181);
  CRYPTO_free(qlog, "ssl/quic/qlog.c", 182);
}

c_fn int ossl_qlog_set_sink_bio(QLOG * qlog, BIO * bio) {
  if (qlog == ((void *)0))
    return 0;
  ossl_qlog_flush(qlog);
  BIO_free_all(qlog->bio);
  qlog->bio = bio;
  ossl_json_set0_sink(&qlog->json, bio);
  return 1;
}

c_fn int ossl_qlog_set_sink_file(QLOG * qlog, FILE * f, int close_flag) {
  BIO * bio;
  if (qlog == ((void *)0))
    return 0;
  bio = BIO_new_fp(f, 1);
  if (bio == ((void *)0))
    return 0;
  if (!ossl_qlog_set_sink_bio(qlog, bio)) {
    BIO_free_all(bio);
    return 0;
  }
  return 1;
}

c_fn int ossl_qlog_set_sink_filename(QLOG * qlog, const char * filename) {
  BIO * bio;
  if (qlog == ((void *)0))
    return 0;
  bio = BIO_new_file(filename, "wb");
  if (bio == ((void *)0))
    return 0;
  if (!ossl_qlog_set_sink_bio(qlog, bio)) {
    BIO_free_all(bio);
    return 0;
  }
  return 1;
}

c_fn int ossl_qlog_flush(QLOG * qlog) {
  if (qlog == ((void *)0))
    return 1;
  return ossl_json_flush(&qlog->json);
}

c_fn int ossl_qlog_set_event_type_enabled(QLOG * qlog, uint32_t event_type, int enabled) {
  if (qlog == ((void *)0) || event_type >= QLOG_EVENT_TYPE_NUM)
    return 0;
  bit_set(qlog->enabled, event_type, enabled);
  return 1;
}

c_fn int ossl_qlog_enabled(QLOG * qlog, uint32_t event_type) {
  if (qlog == ((void *)0))
    return 0;
  return bit_get(qlog->enabled, event_type) != 0;
}

c_fn static void write_str_once(QLOG * qlog, const char * key, char * * p) {
  if (*p == ((void *)0))
    return;
  ossl_json_key(&qlog->json, key);
  ossl_json_str(&qlog->json, *p);
  CRYPTO_free(*p, "ssl/quic/qlog.c", 285);
  *p = ((void *)0);
}

c_fn static void qlog_event_seq_header(QLOG * qlog) {
  if (qlog->header_done)
    return;
  ossl_json_object_begin(&qlog->json);
  {
    ossl_json_key(&qlog->json, "qlog_version");
    ossl_json_str(&qlog->json, "0.3");
    ossl_json_key(&qlog->json, "qlog_format");
    ossl_json_str(&qlog->json, "JSON-SEQ");
    write_str_once(qlog, "title", (char * *)&qlog->info.title);
    write_str_once(qlog, "description", (char * *)&qlog->info.description);
    ossl_json_key(&qlog->json, "trace");
    ossl_json_object_begin(&qlog->json);
    {
      ossl_json_key(&qlog->json, "common_fields");
      ossl_json_object_begin(&qlog->json);
      {
        ossl_json_key(&qlog->json, "time_format");
        ossl_json_str(&qlog->json, "delta");
        ossl_json_key(&qlog->json, "protocol_type");
        ossl_json_array_begin(&qlog->json);
        {
          ossl_json_str(&qlog->json, "QUIC");
        }
        ossl_json_array_end(&qlog->json);
        write_str_once(qlog, "group_id", (char * *)&qlog->info.group_id);
        ossl_json_key(&qlog->json, "system_info");
        ossl_json_object_begin(&qlog->json);
        {
          if (qlog->info.override_process_id != 0) {
            ossl_json_key(&qlog->json, "process_id");
            ossl_json_u64(&qlog->json, qlog->info.override_process_id);
          } else {
            ossl_json_key(&qlog->json, "process_id");
            ossl_json_u64(&qlog->json, (uint64_t)getpid());
          }
        }
        ossl_json_object_end(&qlog->json);
      }
      ossl_json_object_end(&qlog->json);
      ossl_json_key(&qlog->json, "vantage_point");
      ossl_json_object_begin(&qlog->json);
      {
        char buf[128];
        const char * p = buf;
        if (qlog->info.override_impl_name != ((void *)0)) {
          p = qlog->info.override_impl_name;
        } else {
          snprintf(buf, (sizeof((buf))), "OpenSSL/%s (%s)", OpenSSL_version(7), OpenSSL_version(3) + 10);
        }
        ossl_json_key(&qlog->json, "type");
        ossl_json_str(&qlog->json, qlog->info.is_server ? "server" : "client");
        ossl_json_key(&qlog->json, "name");
        ossl_json_str(&qlog->json, p);
      }
      ossl_json_object_end(&qlog->json);
    }
    ossl_json_object_end(&qlog->json);
  }
  ossl_json_object_end(&qlog->json);
  qlog->header_done = 1;
}

c_fn static void qlog_event_prologue(QLOG * qlog) {
  qlog_event_seq_header(qlog);
  ossl_json_object_begin(&qlog->json);
  ossl_json_key(&qlog->json, "name");
  ossl_json_str(&qlog->json, qlog->event_combined_name);
  ossl_json_key(&qlog->json, "data");
  ossl_json_object_begin(&qlog->json);
}

c_fn static void qlog_event_epilogue(QLOG * qlog) {
  ossl_json_object_end(&qlog->json);
  ossl_json_key(&qlog->json, "time");
  if (!qlog->first_event_done) {
    ossl_json_u64(&qlog->json, (ossl_time2ticks(qlog->event_time) / (((uint64_t)1000000000) / 1000)));
    qlog->prev_event_time = qlog->event_time;
    qlog->first_event_done = 1;
  } else {
    OSSL_TIME delta = ossl_time_subtract(qlog->event_time, qlog->prev_event_time);
    ossl_json_u64(&qlog->json, (ossl_time2ticks(delta) / (((uint64_t)1000000000) / 1000)));
    qlog->prev_event_time = qlog->event_time;
  }
  ossl_json_object_end(&qlog->json);
}

c_fn int ossl_qlog_event_try_begin(QLOG * qlog, uint32_t event_type, const char * event_cat, const char * event_name, const char * event_combined_name) {
  if (qlog == ((void *)0))
    return 0;
  if (!__builtin_expect(!!((qlog->event_type == QLOG_EVENT_TYPE_NONE) != 0), 1) || !ossl_qlog_enabled(qlog, event_type))
    return 0;
  qlog->event_type = event_type;
  qlog->event_cat = event_cat;
  qlog->event_name = event_name;
  qlog->event_combined_name = event_combined_name;
  qlog->event_time = qlog->info.now_cb(qlog->info.now_cb_arg);
  qlog_event_prologue(qlog);
  return 1;
}

c_fn void ossl_qlog_event_end(QLOG * qlog) {
  if (!__builtin_expect(!!((qlog != ((void *)0) && qlog->event_type != QLOG_EVENT_TYPE_NONE) != 0), 1))
    return;
  qlog_event_epilogue(qlog);
  qlog->event_type = QLOG_EVENT_TYPE_NONE;
}

c_fn void ossl_qlog_group_begin(QLOG * qlog, const char * name) {
  if (name != ((void *)0))
    ossl_json_key(&qlog->json, name);
  ossl_json_object_begin(&qlog->json);
}

c_fn void ossl_qlog_group_end(QLOG * qlog) {
  ossl_json_object_end(&qlog->json);
}

c_fn void ossl_qlog_array_begin(QLOG * qlog, const char * name) {
  if (name != ((void *)0))
    ossl_json_key(&qlog->json, name);
  ossl_json_array_begin(&qlog->json);
}

c_fn void ossl_qlog_array_end(QLOG * qlog) {
  ossl_json_array_end(&qlog->json);
}

c_fn void ossl_qlog_override_time(QLOG * qlog, OSSL_TIME event_time) {
  qlog->event_time = event_time;
}

c_fn void ossl_qlog_str(QLOG * qlog, const char * name, const char * value) {
  if (name != ((void *)0))
    ossl_json_key(&qlog->json, name);
  ossl_json_str(&qlog->json, value);
}

c_fn void ossl_qlog_str_len(QLOG * qlog, const char * name, const char * value, size_t value_len) {
  if (name != ((void *)0))
    ossl_json_key(&qlog->json, name);
  ossl_json_str_len(&qlog->json, value, value_len);
}

c_fn void ossl_qlog_u64(QLOG * qlog, const char * name, uint64_t value) {
  if (name != ((void *)0))
    ossl_json_key(&qlog->json, name);
  ossl_json_u64(&qlog->json, value);
}

c_fn void ossl_qlog_i64(QLOG * qlog, const char * name, int64_t value) {
  if (name != ((void *)0))
    ossl_json_key(&qlog->json, name);
  ossl_json_i64(&qlog->json, value);
}

c_fn void ossl_qlog_bool(QLOG * qlog, const char * name, _Bool value) {
  if (name != ((void *)0))
    ossl_json_key(&qlog->json, name);
  ossl_json_bool(&qlog->json, value);
}

c_fn void ossl_qlog_bin(QLOG * qlog, const char * name, const void * value, size_t value_len) {
  if (name != ((void *)0))
    ossl_json_key(&qlog->json, name);
  ossl_json_str_hex(&qlog->json, value, value_len);
}

c_struct lexer {
  const char * p;
  const char * term_end;
  const char * end;
};

c_fn static inline int is_term_sep_ws(char c) {
  return c == ' ' || c == '\x0d' || c == '\x0a' || c == '\x09';
}

c_fn static inline int is_name_char(char c) {
  return (ossl_ctype_check((c), (1 | 2))) || ossl_isdigit(c) || c == '_' || c == '-';
}

c_fn static int lex_init(struct lexer * lex, const char * in, size_t in_len) {
  if (in == ((void *)0))
    return 0;
  lex->p = in;
  lex->term_end = in;
  lex->end = in + in_len;
  return 1;
}

c_fn static int lex_do(struct lexer * lex) {
  const char * p = lex->term_end;
  const char * end = lex->end;
  const char * term_end;
  for (; is_term_sep_ws(*p) && p < end; ++p)
    ;
  if (p == end) {
    lex->p = end;
    lex->term_end = end;
    return 0;
  }
  for (term_end = p; !is_term_sep_ws(*term_end) && term_end < end; ++term_end)
    ;
  lex->p = p;
  lex->term_end = term_end;
  return 1;
}

c_fn static int lex_eot(struct lexer * lex) {
  return lex->p == lex->term_end;
}

c_fn static int lex_peek_char(struct lexer * lex) {
  return lex_eot(lex) ? -1 : *lex->p;
}

c_fn static int lex_skip_char(struct lexer * lex) {
  if (lex_eot(lex))
    return 0;
  ++lex->p;
  return 1;
}

c_fn static int lex_match(struct lexer * lex, const char * s, size_t s_len) {
  if ((size_t)(lex->term_end - lex->p) != s_len)
    return 0;
  if (memcmp(lex->p, s, s_len))
    return 0;
  return 1;
}

c_fn static void lex_get_rest(struct lexer * lex, const char * * str, size_t * str_l) {
  *str = lex->p;
  *str_l = lex->term_end - lex->p;
}

c_fn static int lex_extract_to(struct lexer * lex, char c, const char * * str, size_t * str_l) {
  const char * p = lex->p;
  const char * term_end = lex->term_end;
  const char * s;
  for (s = p; s < term_end && *s != c; ++s)
    ;
  if (s == term_end)
    return 0;
  *str = p;
  *str_l = s - p;
  lex->p = ++s;
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static int filter_match_event(const char * cat, size_t cat_l, const char * event, size_t event_l, const char * expect_cat, const char * expect_event) {
  size_t expect_cat_l = strlen(expect_cat);
  size_t expect_event_l = strlen(expect_event);
  if ((cat != ((void *)0) && cat_l != expect_cat_l) || (event != ((void *)0) && event_l != expect_event_l) || (cat != ((void *)0) && memcmp(cat, expect_cat, expect_cat_l)) || (event != ((void *)0) && memcmp(event, expect_event, expect_event_l)))
    return 0;
  return 1;
}

c_fn static void filter_apply(size_t * enabled, int add, const char * cat, size_t cat_l, const char * event, size_t event_l) {
  if (filter_match_event(cat, cat_l, event, event_l, "connectivity", "connection_started"))
    bit_set(enabled, QLOG_EVENT_TYPE_connectivity_connection_started, add);
  if (filter_match_event(cat, cat_l, event, event_l, "connectivity", "connection_state_updated"))
    bit_set(enabled, QLOG_EVENT_TYPE_connectivity_connection_state_updated, add);
  if (filter_match_event(cat, cat_l, event, event_l, "connectivity", "connection_closed"))
    bit_set(enabled, QLOG_EVENT_TYPE_connectivity_connection_closed, add);
  if (filter_match_event(cat, cat_l, event, event_l, "transport", "parameters_set"))
    bit_set(enabled, QLOG_EVENT_TYPE_transport_parameters_set, add);
  if (filter_match_event(cat, cat_l, event, event_l, "transport", "packet_sent"))
    bit_set(enabled, QLOG_EVENT_TYPE_transport_packet_sent, add);
  if (filter_match_event(cat, cat_l, event, event_l, "transport", "packet_received"))
    bit_set(enabled, QLOG_EVENT_TYPE_transport_packet_received, add);
  if (filter_match_event(cat, cat_l, event, event_l, "recovery", "packet_lost"))
    bit_set(enabled, QLOG_EVENT_TYPE_recovery_packet_lost, add);
}

c_fn static int lex_fail(struct lexer * lex, const char * msg) {
  lex->p = lex->term_end = lex->end;
  return 0;
}

c_fn static int validate_name(const char * * p, size_t * l) {
  const char * p_ = *p;
  size_t i;
  size_t l_ = *l;
  if (l_ == 1 && *p_ == '*') {
    *p = ((void *)0);
    *l = 0;
    return 1;
  }
  if (l_ == 0)
    return 0;
  for (i = 0; i < l_; ++i)
    if (!is_name_char(p_[i]))
      return 0;
  return 1;
}

c_fn int ossl_qlog_set_filter(QLOG * qlog, const char * filter) {
  struct lexer lex = { 0 };
  char c;
  const char * cat;
  const char * event;
  size_t cat_l;
  size_t event_l;
  size_t enabled[1];
  int add;
  memcpy(enabled, qlog->enabled, (sizeof((enabled))));
  if (!lex_init(&lex, filter, strlen(filter)))
    return 0;
  while (lex_do(&lex)) {
    c = lex_peek_char(&lex);
    if (c == '+' || c == '-') {
      add = (c == '+');
      lex_skip_char(&lex);
      c = lex_peek_char(&lex);
      if (!is_name_char(c) && c != '*')
        return lex_fail(&lex, "expected alphanumeric name or '*' after +/-");
    } else
      if (!is_name_char(c) && c != '*') {
        return lex_fail(&lex, "expected +/- or alphanumeric name or '*'");
      } else {
        add = 1;
      }
    if (lex_match(&lex, "*", 1)) {
      filter_apply(enabled, add, ((void *)0), 0, ((void *)0), 0);
      continue;
    }
    if (!lex_extract_to(&lex, ':', &cat, &cat_l))
      return lex_fail(&lex, "expected ':' after category name");
    lex_get_rest(&lex, &event, &event_l);
    if (!validate_name(&cat, &cat_l))
      return lex_fail(&lex, "expected alphanumeric category name or '*'");
    if (!validate_name(&event, &event_l))
      return lex_fail(&lex, "expected alphanumeric event name or '*'");
    filter_apply(enabled, add, cat, cat_l, event, event_l);
  }
  memcpy(qlog->enabled, enabled, (sizeof((enabled))));
  return 1;
}

c_tu_end sourceTU

end OpenSSL.SslQuic.Qlog
