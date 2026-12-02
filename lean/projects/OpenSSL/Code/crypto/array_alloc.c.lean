import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Crypto.ArrayAlloc

open C99

c_tu_begin sourceTU "crypto/array_alloc.c"


c_typedef unsigned long size_t;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_aligned_alloc(size_t, size_t, void **, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_aligned_alloc(size_t num, size_t align, void * * freeptr, const char * file, int line);

c_proto void * CRYPTO_realloc(void * addr, size_t num, const char * file, int line);

c_proto void * CRYPTO_clear_realloc(void * addr, size_t old_num, size_t num, const char * file, int line);

c_pp "void * CRYPTO_secure_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_secure_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_secure_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_secure_zalloc(size_t num, const char * file, int line);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_pp "__attribute__((unused))"
c_fn static inline size_t safe_mul_size_t(size_t a, size_t b, int * err) {
  size_t r;
  if (!__builtin_mul_overflow(a, b, &r))
    return r;
  *err |= 1;
  return r;
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_report_alloc_err_ex(const char *const file, const int line, const int reason) {
  if (file != ((void *)0) || line != 0) {
    ERR_new();
    ERR_set_debug(file, line, ((void *)0));
    ERR_set_error(15, reason, ((void *)0));
  }
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_report_alloc_err_of(const char *const file, const int line) {
  ossl_report_alloc_err_ex(file, line, 127);
}

c_pp "__attribute__((unused))"
c_fn static inline _Bool ossl_size_mul(const size_t num, const size_t size, size_t * bytes, const char *const file, const int line) {
  int err = 0;
  *bytes = safe_mul_size_t(num, size, &err);
  if (__builtin_expect(!!(err != 0), 0)) {
    ossl_report_alloc_err_of(file, line);
    return 0;
  }
  return 1;
}

c_pp "void * CRYPTO_malloc_array(size_t, size_t, const char *, int) __attribute__((malloc));"
c_fn void * CRYPTO_malloc_array(size_t num, size_t size, const char * file, int line) {
  size_t bytes;
  if (__builtin_expect(!!(!ossl_size_mul(num, size, &bytes, file, line)), 0))
    return ((void *)0);
  return CRYPTO_malloc(bytes, file, line);
}

c_pp "void * CRYPTO_calloc(size_t, size_t, const char *, int) __attribute__((malloc));"
c_fn void * CRYPTO_calloc(size_t num, size_t size, const char * file, int line) {
  size_t bytes;
  if (__builtin_expect(!!(!ossl_size_mul(num, size, &bytes, file, line)), 0))
    return ((void *)0);
  return CRYPTO_zalloc(bytes, file, line);
}

c_pp "void * CRYPTO_aligned_alloc_array(size_t, size_t, size_t, void **, const char *, int) __attribute__((malloc));"
c_fn void * CRYPTO_aligned_alloc_array(size_t num, size_t size, size_t align, void * * freeptr, const char * file, int line) {
  size_t bytes;
  if (__builtin_expect(!!(!ossl_size_mul(num, size, &bytes, file, line)), 0)) {
    *freeptr = ((void *)0);
    return ((void *)0);
  }
  return CRYPTO_aligned_alloc(bytes, align, freeptr, file, line);
}

c_fn void * CRYPTO_realloc_array(void * addr, size_t num, size_t size, const char * file, int line) {
  size_t bytes;
  if (__builtin_expect(!!(!ossl_size_mul(num, size, &bytes, file, line)), 0))
    return ((void *)0);
  return CRYPTO_realloc(addr, bytes, file, line);
}

c_fn void * CRYPTO_clear_realloc_array(void * addr, size_t old_num, size_t num, size_t size, const char * file, int line) {
  size_t old_bytes;
  size_t bytes = 0;
  if (__builtin_expect(!!(!ossl_size_mul(old_num, size, &old_bytes, file, line) || !ossl_size_mul(num, size, &bytes, file, line)), 0))
    return ((void *)0);
  return CRYPTO_clear_realloc(addr, old_bytes, bytes, file, line);
}

c_pp "void * CRYPTO_secure_malloc_array(size_t, size_t, const char *, int) __attribute__((malloc));"
c_fn void * CRYPTO_secure_malloc_array(size_t num, size_t size, const char * file, int line) {
  size_t bytes;
  if (__builtin_expect(!!(!ossl_size_mul(num, size, &bytes, file, line)), 0))
    return ((void *)0);
  return CRYPTO_secure_malloc(bytes, file, line);
}

c_pp "void * CRYPTO_secure_calloc(size_t, size_t, const char *, int) __attribute__((malloc));"
c_fn void * CRYPTO_secure_calloc(size_t num, size_t size, const char * file, int line) {
  size_t bytes;
  if (__builtin_expect(!!(!ossl_size_mul(num, size, &bytes, file, line)), 0))
    return ((void *)0);
  return CRYPTO_secure_zalloc(bytes, file, line);
}

c_tu_end sourceTU

end OpenSSL.Crypto.ArrayAlloc
