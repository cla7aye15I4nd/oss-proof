import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoBio.BioPrint

open C99

c_tu_begin sourceTU "crypto/bio/bio_print.c"

c_include "stdarg.h"


c_typedef unsigned long size_t;

c_fwd struct __va_list_tag;

c_pp "extern int vsnprintf(char *restrict, size_t, const char *restrict, __builtin_va_list ) __attribute__((nothrow));"
c_proto extern int vsnprintf(char * __s, size_t __maxlen, const char * __format, va_list __arg);

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto int BIO_write(BIO * b, const void * data, int dlen);

c_proto int BIO_vprintf(BIO * bio, const char * format, va_list args);

c_fn int BIO_printf(BIO * bio, const char * format, ...) {
  va_list args;
  int ret;
  __builtin_va_start(args, format);
  ret = BIO_vprintf(bio, format, args);
  __builtin_va_end(args);
  return ret;
}

c_fn int BIO_vprintf(BIO * bio, const char * format, va_list args) {
  va_list cp_args;
  int sz;
  int ret = -1;
  char buf[512];
  char * abuf;
  const char * fmt;
  fmt = format;
  __builtin_va_copy(cp_args, args);
  sz = vsnprintf(buf, (sizeof((buf))), fmt, args);
  if (sz >= 0) {
    if ((size_t)sz >= (sizeof((buf)))) {
      sz += 1;
      abuf = (char *)CRYPTO_malloc(sz, "crypto/bio/bio_print.c", 63);
      if (abuf == ((void *)0)) {
        ret = -1;
      } else {
        sz = vsnprintf(abuf, sz, fmt, cp_args);
        ret = BIO_write(bio, abuf, sz);
        CRYPTO_free(abuf, "crypto/bio/bio_print.c", 69);
      }
    } else {
      ret = BIO_write(bio, buf, sz);
    }
  }
  __builtin_va_end(cp_args);
  return ret;
}

c_fn int BIO_snprintf(char * buf, size_t n, const char * format, ...) {
  va_list args;
  int ret;
  __builtin_va_start(args, format);
  ret = vsnprintf(buf, n, format, args);
  if ((size_t)ret >= n)
    ret = -1;
  __builtin_va_end(args);
  return ret;
}

c_fn int BIO_vsnprintf(char * buf, size_t n, const char * format, va_list args) {
  int ret;
  ret = vsnprintf(buf, n, format, args);
  if ((size_t)ret >= n)
    ret = -1;
  return ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoBio.BioPrint
