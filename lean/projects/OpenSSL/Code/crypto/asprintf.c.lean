import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Crypto.Asprintf

open C99

c_tu_begin sourceTU "crypto/asprintf.c"

c_include "stdarg.h"


c_fwd struct __va_list_tag;

c_typedef unsigned long size_t;

c_pp "extern int vsnprintf(char *restrict, size_t, const char *restrict, __builtin_va_list ) __attribute__((nothrow));"
c_proto extern int vsnprintf(char * __s, size_t __maxlen, const char * __format, va_list __arg);

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto int ossl_vasprintf(char * * str, const char * format, va_list args);

c_fn int ossl_vasprintf(char * * str, const char * format, va_list args) {
  char * candidate = ((void *)0);
  size_t candidate_len = 64;
  size_t tmp_len = 0;
  char * tmp = ((void *)0);
  int ret;
  if ((candidate = CRYPTO_malloc(candidate_len, "crypto/asprintf.c", 23)) == ((void *)0))
    goto err;
  va_list args_copy;
  __builtin_va_copy(args_copy, args);
  ret = vsnprintf(candidate, candidate_len, format, args_copy);
  __builtin_va_end(args_copy);
  if (ret < 0)
    goto err;
  if ((size_t)ret >= candidate_len) {
    tmp_len = (size_t)ret + 1;
    if ((tmp = CRYPTO_malloc(tmp_len, "crypto/asprintf.c", 35)) == ((void *)0))
      goto err;
    CRYPTO_clear_free(candidate, candidate_len, "crypto/asprintf.c", 37);
    candidate = tmp;
    candidate_len = tmp_len;
    tmp = ((void *)0);
    ret = vsnprintf(candidate, candidate_len, format, args);
  }
  if (ret < 0 || (size_t)ret >= candidate_len)
    goto err;
  *str = candidate;
  return ret;
  err:
  CRYPTO_clear_free(candidate, candidate_len, "crypto/asprintf.c", 50);
  CRYPTO_clear_free(tmp, tmp_len, "crypto/asprintf.c", 51);
  *str = ((void *)0);
  return -1;
}

c_fn int ossl_asprintf(char * * str, const char * format, ...) {
  va_list args;
  int ret;
  __builtin_va_start(args, format);
  ret = ossl_vasprintf(str, format, args);
  __builtin_va_end(args);
  return ret;
}

c_tu_end sourceTU

end OpenSSL.Crypto.Asprintf
