import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Crypto.AlignedAlloc

open C99

c_tu_begin sourceTU "crypto/aligned_alloc.c"


c_typedef unsigned long uintptr_t;

c_typedef unsigned long size_t;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_pp "__attribute__((unused))"
c_fn static inline size_t safe_add_size_t(size_t a, size_t b, int * err) {
  size_t r;
  if (!__builtin_add_overflow(a, b, &r))
    return r;
  *err |= 1;
  return a + b;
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
c_fn static inline void ossl_report_alloc_err_inv(const char *const file, const int line) {
  ossl_report_alloc_err_ex(file, line, (262 | (2 << 18L)));
}

c_pp "__attribute__((unused))"
c_fn static inline _Bool ossl_size_add(const size_t size1, const size_t size2, size_t * bytes, const char *const file, const int line) {
  int err = 0;
  *bytes = safe_add_size_t(size1, size2, &err);
  if (__builtin_expect(!!(err != 0), 0)) {
    ossl_report_alloc_err_of(file, line);
    return 0;
  }
  return 1;
}

c_fn void * ossl_malloc_align(size_t num, size_t alignment, void * * freeptr, const char * file, int line) {
  size_t alloc_bytes;
  void * ret;
  *freeptr = ((void *)0);
  if (alignment == 0 || (alignment & (alignment - 1)) != 0 || alignment > 65536) {
    ossl_report_alloc_err_inv(file, line);
    return ((void *)0);
  }
  if (__builtin_expect(!!(!ossl_size_add(num, alignment, &alloc_bytes, file, line)), 0))
    return ((void *)0);
  *freeptr = CRYPTO_malloc(alloc_bytes, file, line);
  if (*freeptr == ((void *)0))
    return ((void *)0);
  ret = (void *)((char *)*freeptr + (alignment - 1));
  ret = (void *)((uintptr_t)ret & (uintptr_t)(~(alignment - 1)));
  return ret;
}

c_tu_end sourceTU

end OpenSSL.Crypto.AlignedAlloc
