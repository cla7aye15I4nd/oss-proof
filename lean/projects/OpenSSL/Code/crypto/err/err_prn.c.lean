import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoErr.ErrPrn

open C99

c_tu_begin sourceTU "crypto/err/err_prn.c"


c_typedef unsigned long size_t;

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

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

c_typedef unsigned long pthread_t;

c_pp "extern char * strstr(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern char * strstr(const char * __haystack, const char * __needle);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_proto char * CRYPTO_strndup(const char * str, size_t s, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_typedef pthread_t CRYPTO_THREAD_ID;

c_proto CRYPTO_THREAD_ID CRYPTO_THREAD_get_current_id(void);

c_proto BIO * BIO_new_fp(FILE * stream, int close_flag);

c_proto int BIO_free(BIO * a);

c_proto int BIO_write(BIO * b, const void * data, int dlen);

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

c_pp "__attribute__((unused))"
c_fn static inline int ERR_GET_LIB(unsigned long errcode) {
  if ((((errcode) & ((unsigned int)2147483647 + 1)) != 0))
    return 2;
  return (errcode >> 23L) & 255;
}

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto unsigned long ERR_get_error_all(const char * * file, int * line, const char * * func, const char * * data, int * flags);

c_proto unsigned long ERR_peek_last_error(void);

c_proto unsigned long ERR_peek_last_error_all(const char * * file, int * line, const char * * func, const char * * data, int * flags);

c_proto void ERR_print_errors_cb(int (*cb)(const char *, size_t, void *), void * u);

c_proto void ERR_add_error_data(int num, ...);

c_proto void ERR_add_error_txt(const char * sepr, const char * txt);

c_proto char * ossl_buf2hexstr_sep(const unsigned char * buf, long buflen, char sep);

c_proto void ossl_err_string_int(unsigned long e, const char * func, char * buf, size_t len);

c_fn void ERR_print_errors_cb(int (*cb)(const char *, size_t, void *), void * u) {
  CRYPTO_THREAD_ID tid = CRYPTO_THREAD_get_current_id();
  unsigned long l;
  const char * file;
  const char * data;
  const char * func;
  int line;
  int flags;
  while ((l = ERR_get_error_all(&file, &line, &func, &data, &flags)) != 0) {
    char buf[4096] = "";
    char * hex = ((void *)0);
    int offset;
    if ((flags & 2) == 0)
      data = "";
    hex = ossl_buf2hexstr_sep((const unsigned char *)&tid, (sizeof((tid))), '\x00');
    snprintf(buf, (sizeof((buf))), "%s:", hex == ((void *)0) ? "<null>" : hex);
    offset = (int)strlen(buf);
    ossl_err_string_int(l, func, buf + offset, (sizeof((buf))) - offset);
    offset += (int)strlen(buf + offset);
    snprintf(buf + offset, (sizeof((buf))) - offset, ":%s:%d:%s\x0a", file, line, data);
    CRYPTO_free(hex, "crypto/err/err_prn.c", 41);
    if (cb(buf, strlen(buf), u) <= 0)
      break;
  }
}

c_fn static void put_error(int lib, const char * func, int reason, const char * file, int line) {
  ERR_new();
  ERR_set_debug(file, line, func);
  ERR_set_error(lib, reason, ((void *)0));
}

c_fn void ERR_add_error_txt(const char * separator, const char * txt) {
  const char * file = ((void *)0);
  int line;
  const char * func = ((void *)0);
  const char * data = ((void *)0);
  int flags;
  unsigned long err = ERR_peek_last_error();
  if (separator == ((void *)0))
    separator = "";
  if (err == 0)
    put_error(1, ((void *)0), 0, "", 0);
  do {
    size_t available_len;
    size_t data_len;
    const char * curr = txt;
    const char * next = txt;
    const char * leading_separator = separator;
    int trailing_separator = 0;
    char * tmp;
    ERR_peek_last_error_all(&file, &line, &func, &data, &flags);
    if ((flags & 2) == 0) {
      data = "";
      leading_separator = "";
    }
    data_len = strlen(data);
    if (data_len >= (4096 - 100) || strlen(separator) >= (size_t)((4096 - 100) - data_len))
      available_len = 0;
    else
      available_len = (4096 - 100) - data_len - strlen(separator) - 1;
    if (*separator == '\x00') {
      const size_t len_next = strlen(next);
      if (len_next <= available_len) {
        next += len_next;
        curr = ((void *)0);
      } else {
        next += available_len;
        curr = next;
      }
    } else {
      while (*next != '\x00' && (size_t)(next - txt) <= available_len) {
        curr = next;
        next = strstr(curr, separator);
        if (next != ((void *)0)) {
          next += strlen(separator);
          trailing_separator = *next == '\x00';
        } else {
          next = curr + strlen(curr);
        }
      }
      if ((size_t)(next - txt) <= available_len)
        curr = ((void *)0);
    }
    if (curr != ((void *)0)) {
      if (curr != txt) {
        tmp = CRYPTO_strndup(txt, curr - txt, "crypto/err/err_prn.c", 121);
        if (tmp == ((void *)0))
          return;
        ERR_add_error_data(2, separator, tmp);
        CRYPTO_free(tmp, "crypto/err/err_prn.c", 125);
      }
      put_error(ERR_GET_LIB(err), func, err, file, line);
      txt = curr;
    } else {
      if (trailing_separator) {
        tmp = CRYPTO_strndup(txt, next - strlen(separator) - txt, "crypto/err/err_prn.c", 131);
        if (tmp == ((void *)0))
          return;
        ERR_add_error_data(2, leading_separator, tmp);
        CRYPTO_free(tmp, "crypto/err/err_prn.c", 136);
      } else {
        ERR_add_error_data(2, leading_separator, txt);
      }
      txt = next;
    }
  } while (*txt != '\x00');
}

c_fn void ERR_add_error_mem_bio(const char * separator, BIO * bio) {
  if (bio != ((void *)0)) {
    char * str;
    long len = BIO_ctrl(bio, 3, 0, (char *)(&str));
    if (len > 0) {
      if (str[len - 1] != '\x00') {
        if (BIO_write(bio, "", 1) <= 0)
          return;
        len = BIO_ctrl(bio, 3, 0, (char *)(&str));
      }
      if (len > 1)
        ERR_add_error_txt(separator, str);
    }
  }
}

c_fn static int print_bio(const char * str, size_t len, void * bp) {
  return BIO_write((BIO *)bp, str, (int)len);
}

c_fn void ERR_print_errors(BIO * bp) {
  ERR_print_errors_cb(print_bio, bp);
}

c_fn void ERR_print_errors_fp(FILE * fp) {
  BIO * bio = BIO_new_fp(fp, 0);
  if (bio == ((void *)0))
    return;
  ERR_print_errors_cb(print_bio, bio);
  BIO_free(bio);
}

c_tu_end sourceTU

end OpenSSL.CryptoErr.ErrPrn
