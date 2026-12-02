import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoErr.ErrBlocks

open C99

c_tu_begin sourceTU "crypto/err/err_blocks.c"

c_include "stdarg.h"


c_typedef unsigned long size_t;

c_fwd struct __va_list_tag;

c_pp "extern int vsnprintf(char *restrict, size_t, const char *restrict, __builtin_va_list ) __attribute__((nothrow));"
c_proto extern int vsnprintf(char * __s, size_t __maxlen, const char * __format, va_list __arg);

c_pp "extern char * strcpy(char *restrict, const char *restrict) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern char * strcpy(char * __dest, const char * __src);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_fwd struct err_state_st;

c_typedef struct err_state_st ERR_STATE;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void * CRYPTO_realloc(void * addr, size_t num, const char * file, int line);

c_proto void ERR_vset_error(int lib, int reason, const char * fmt, va_list args);

c_struct err_state_st {
  int err_flags[16];
  int err_marks[16];
  unsigned long err_buffer[16];
  char * err_data[16];
  size_t err_data_size[16];
  int err_data_flags[16];
  char * err_file[16];
  int err_line[16];
  char * err_func[16];
  int top;
  int bottom;
};

c_fn static inline void err_get_slot(ERR_STATE * es) {
  es->top = (es->top + 1) % 16;
  if (es->top == es->bottom)
    es->bottom = (es->bottom + 1) % 16;
}

c_fn static inline void err_clear_data(ERR_STATE * es, size_t i, int deall) {
  if (es->err_data_flags[i] & 1) {
    if (deall) {
      CRYPTO_free(es->err_data[i], "crypto/err/err_local.h", 45);
      es->err_data[i] = ((void *)0);
      es->err_data_size[i] = 0;
      es->err_data_flags[i] = 0;
    } else
      if (es->err_data[i] != ((void *)0)) {
        es->err_data[i][0] = '\x00';
        es->err_data_flags[i] = 1;
      }
  } else {
    es->err_data[i] = ((void *)0);
    es->err_data_size[i] = 0;
    es->err_data_flags[i] = 0;
  }
}

c_fn static inline void err_set_error(ERR_STATE * es, size_t i, int lib, int reason) {
  es->err_buffer[i] = lib == 2 ? (unsigned int)(((unsigned int)2147483647 + 1) | reason) : ((((unsigned long)(lib) & 255) << 23L) | (((unsigned long)(reason) & 8388607)));
}

c_fn static inline void err_set_debug(ERR_STATE * es, size_t i, const char * file, int line, const char * fn) {
  CRYPTO_free(es->err_file[i], "crypto/err/err_local.h", 76);
  if (file == ((void *)0) || file[0] == '\x00')
    es->err_file[i] = ((void *)0);
  else
    if ((es->err_file[i] = CRYPTO_malloc(strlen(file) + 1, ((void *)0), 0)) != ((void *)0))
      strcpy(es->err_file[i], file);
  es->err_line[i] = line;
  CRYPTO_free(es->err_func[i], "crypto/err/err_local.h", 86);
  if (fn == ((void *)0) || fn[0] == '\x00')
    es->err_func[i] = ((void *)0);
  else
    if ((es->err_func[i] = CRYPTO_malloc(strlen(fn) + 1, ((void *)0), 0)) != ((void *)0))
      strcpy(es->err_func[i], fn);
}

c_fn static inline void err_set_data(ERR_STATE * es, size_t i, void * data, size_t datasz, int flags) {
  if ((es->err_data_flags[i] & 1) != 0)
    CRYPTO_free(es->err_data[i], "crypto/err/err_local.h", 99);
  es->err_data[i] = data;
  es->err_data_size[i] = datasz;
  es->err_data_flags[i] = flags;
}

c_fn static inline void err_clear(ERR_STATE * es, size_t i, int deall) {
  err_clear_data(es, i, (deall));
  es->err_marks[i] = 0;
  es->err_flags[i] = 0;
  es->err_buffer[i] = 0;
  es->err_line[i] = -1;
  CRYPTO_free(es->err_file[i], "crypto/err/err_local.h", 112);
  es->err_file[i] = ((void *)0);
  CRYPTO_free(es->err_func[i], "crypto/err/err_local.h", 114);
  es->err_func[i] = ((void *)0);
}

c_proto ERR_STATE * ossl_err_get_state_int(int save_sys_error);

c_fn void ERR_new(void) {
  ERR_STATE * es;
  es = ossl_err_get_state_int(1);
  if (es == ((void *)0))
    return;
  err_get_slot(es);
  err_clear(es, es->top, 0);
}

c_fn void ERR_set_debug(const char * file, int line, const char * func) {
  ERR_STATE * es;
  es = ossl_err_get_state_int(1);
  if (es == ((void *)0))
    return;
  err_set_debug(es, es->top, file, line, func);
}

c_fn void ERR_set_error(int lib, int reason, const char * fmt, ...) {
  va_list args;
  __builtin_va_start(args, fmt);
  ERR_vset_error(lib, reason, fmt, args);
  __builtin_va_end(args);
}

c_fn void ERR_vset_error(int lib, int reason, const char * fmt, va_list args) {
  ERR_STATE * es;
  char * buf = ((void *)0);
  size_t buf_size = 0;
  unsigned long flags = 0;
  size_t i;
  es = ossl_err_get_state_int(1);
  if (es == ((void *)0))
    return;
  i = es->top;
  if (fmt != ((void *)0)) {
    int printed_len = 0;
    char * rbuf = ((void *)0);
    buf = es->err_data[i];
    buf_size = es->err_data_size[i];
    es->err_data[i] = ((void *)0);
    es->err_data_flags[i] = 0;
    if (buf_size < 1024 && (rbuf = CRYPTO_realloc(buf, 1024, "crypto/err/err_blocks.c", 83)) != ((void *)0)) {
      buf = rbuf;
      buf_size = 1024;
    }
    if (buf != ((void *)0)) {
      printed_len = vsnprintf(buf, buf_size, fmt, args);
    }
    if (printed_len < 0 || (size_t)printed_len >= buf_size)
      printed_len = 0;
    if (buf != ((void *)0))
      buf[printed_len] = '\x00';
    if ((rbuf = CRYPTO_realloc(buf, printed_len + 1, "crypto/err/err_blocks.c", 102)) != ((void *)0)) {
      buf = rbuf;
      buf_size = printed_len + 1;
      buf[printed_len] = '\x00';
    }
    if (buf != ((void *)0))
      flags = 1 | 2;
  }
  err_clear_data(es, es->top, 0);
  err_set_error(es, es->top, lib, reason);
  if (fmt != ((void *)0))
    err_set_data(es, es->top, buf, buf_size, flags);
}

c_tu_end sourceTU

end OpenSSL.CryptoErr.ErrBlocks
