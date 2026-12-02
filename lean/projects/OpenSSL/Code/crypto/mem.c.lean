import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Crypto.Mem

open C99

c_tu_begin sourceTU "crypto/mem.c"


c_typedef unsigned long size_t;

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void * realloc(void *, size_t) __attribute__((nothrow));"
c_proto extern void * realloc(void * __ptr, size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_pp "extern int posix_memalign(void **, size_t, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern int posix_memalign(void * * __memptr, size_t __alignment, size_t __size);

c_typedef void * (*CRYPTO_malloc_fn)(size_t, const char *, int);

c_typedef void * (*CRYPTO_realloc_fn)(void *, size_t, const char *, int);

c_typedef void (*CRYPTO_free_fn)(void *, const char *, int);

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto void * CRYPTO_realloc(void * addr, size_t num, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto void * ossl_malloc_align(size_t num, size_t alignment, void * * freeptr, const char * file, int line);

c_pp "__attribute__((unused))"
c_fn static inline void ossl_report_alloc_err_ex(const char *const file, const int line, const int reason) {
  if (file != ((void *)0) || line != 0) {
    ERR_new();
    ERR_set_debug(file, line, ((void *)0));
    ERR_set_error(15, reason, ((void *)0));
  }
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_report_alloc_err(const char *const file, const int line) {
  ossl_report_alloc_err_ex(file, line, (256 | ((1 << 18L) | (2 << 18L))));
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_report_alloc_err_inv(const char *const file, const int line) {
  ossl_report_alloc_err_ex(file, line, (262 | (2 << 18L)));
}

c_global static int allow_customize = 1;

c_global static CRYPTO_malloc_fn malloc_impl = CRYPTO_malloc;

c_global static CRYPTO_realloc_fn realloc_impl = CRYPTO_realloc;

c_global static CRYPTO_free_fn free_impl = CRYPTO_free;

c_fn int CRYPTO_set_mem_functions(CRYPTO_malloc_fn malloc_fn, CRYPTO_realloc_fn realloc_fn, CRYPTO_free_fn free_fn) {
  if (!allow_customize)
    return 0;
  if (malloc_fn != ((void *)0))
    malloc_impl = malloc_fn;
  if (realloc_fn != ((void *)0))
    realloc_impl = realloc_fn;
  if (free_fn != ((void *)0))
    free_impl = free_fn;
  return 1;
}

c_fn void CRYPTO_get_mem_functions(CRYPTO_malloc_fn * malloc_fn, CRYPTO_realloc_fn * realloc_fn, CRYPTO_free_fn * free_fn) {
  if (malloc_fn != ((void *)0))
    *malloc_fn = malloc_impl;
  if (realloc_fn != ((void *)0))
    *realloc_fn = realloc_impl;
  if (free_fn != ((void *)0))
    *free_fn = free_impl;
}

c_fn void * CRYPTO_malloc(size_t num, const char * file, int line) {
  void * ptr;
  ;
  ;
  if (malloc_impl != CRYPTO_malloc) {
    ptr = malloc_impl(num, file, line);
    if (ptr != ((void *)0) || num == 0)
      return ptr;
    goto err;
  }
  if (__builtin_expect(!!(num == 0), 0))
    return ((void *)0);
  if (allow_customize) {
    ;
    allow_customize = 0;
  }
  ptr = malloc(num);
  if (__builtin_expect(!!(ptr != ((void *)0)), 1))
    return ptr;
  err:
  ossl_report_alloc_err(file, line);
  return ((void *)0);
}

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_fn void * CRYPTO_zalloc(size_t num, const char * file, int line) {
  void * ret;
  ret = CRYPTO_malloc(num, file, line);
  if (ret != ((void *)0))
    memset(ret, 0, num);
  return ret;
}

c_pp "void * CRYPTO_aligned_alloc(size_t, size_t, void **, const char *, int) __attribute__((malloc));"
c_fn void * CRYPTO_aligned_alloc(size_t num, size_t alignment, void * * freeptr, const char * file, int line) {
  *freeptr = ((void *)0);
  if (alignment == 0 || (alignment & (alignment - 1)) != 0 || alignment > 65536) {
    ossl_report_alloc_err_inv(file, line);
    return ((void *)0);
  }
  if (malloc_impl == CRYPTO_malloc) {
    void * ret;
    if (alignment < (sizeof(void *)))
      alignment = (sizeof(void *));
    if (posix_memalign(&ret, alignment, num) == 0) {
      *freeptr = ret;
      return ret;
    }
  }
  return ossl_malloc_align(num, alignment, freeptr, file, line);
}

c_fn void * CRYPTO_realloc(void * str, size_t num, const char * file, int line) {
  void * ret;
  ;
  ;
  if (realloc_impl != CRYPTO_realloc) {
    ret = realloc_impl(str, num, file, line);
    if (num == 0 || ret != ((void *)0))
      return ret;
    goto err;
  }
  if (str == ((void *)0))
    return CRYPTO_malloc(num, file, line);
  if (num == 0) {
    CRYPTO_free(str, file, line);
    return ((void *)0);
  }
  ret = realloc(str, num);
  err:
  if (num != 0 && ret == ((void *)0))
    ossl_report_alloc_err(file, line);
  return ret;
}

c_fn void * CRYPTO_clear_realloc(void * str, size_t old_len, size_t num, const char * file, int line) {
  void * ret = ((void *)0);
  if (str == ((void *)0))
    return CRYPTO_malloc(num, file, line);
  if (num == 0) {
    CRYPTO_clear_free(str, old_len, file, line);
    return ((void *)0);
  }
  if (num < old_len) {
    OPENSSL_cleanse((char *)str + num, old_len - num);
    return str;
  }
  ret = CRYPTO_malloc(num, file, line);
  if (ret != ((void *)0)) {
    memcpy(ret, str, old_len);
    CRYPTO_clear_free(str, old_len, file, line);
  }
  return ret;
}

c_fn void CRYPTO_free(void * str, const char * file, int line) {
  ;
  if (free_impl != CRYPTO_free) {
    free_impl(str, file, line);
    return;
  }
  free(str);
}

c_fn void CRYPTO_clear_free(void * str, size_t num, const char * file, int line) {
  if (str == ((void *)0))
    return;
  if (num)
    OPENSSL_cleanse(str, num);
  CRYPTO_free(str, file, line);
}

c_tu_end sourceTU

end OpenSSL.Crypto.Mem
