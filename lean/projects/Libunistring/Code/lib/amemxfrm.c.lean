import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.Lib.Amemxfrm

open C99

c_tu_begin sourceTU "lib/amemxfrm.c"


c_typedef unsigned long size_t;

c_proto extern char * libunistring_amemxfrm(char * s, size_t n, char * resultbuf, size_t * lengthp);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void * realloc(void *, size_t) __attribute__((nothrow));"
c_proto extern void * realloc(void * __ptr, size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern unsigned long strxfrm(char *restrict, const char *restrict, size_t) __attribute__((nothrow, nonnull(2)));"
c_proto extern unsigned long strxfrm(char * __dest, const char * __src, size_t __n);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_pp "inline"
c_fn _Bool libunistring_memeq(const void * __s1, const void * __s2, size_t __n) {
  return !memcmp(__s1, __s2, __n);
}

c_pp "inline"
c_fn _Bool libunistring_streq(const char * __s1, const char * __s2) {
  return !strcmp(__s1, __s2);
}

c_pp "inline const char * libunistring__gl_strnul(const char *) __attribute__((pure, nonnull(1)));"
c_pp "inline"
c_proto const char * libunistring__gl_strnul(const char * string);

c_pp "inline"
c_fn const char * libunistring__gl_strnul(const char * string) {
  return string + strlen(string);
}

c_fn char * libunistring_amemxfrm(char * s, size_t n, char * resultbuf, size_t * lengthp) {
  char * result;
  size_t allocated;
  if (resultbuf != ((void *)0) && *lengthp > 0) {
    result = resultbuf;
    allocated = *lengthp;
  } else {
    allocated = (n > 0 ? n : 1);
    result = (char *)malloc(allocated);
    if (result == ((void *)0))
      goto out_of_memory_2;
  }
  size_t length = 0;
  char orig_sentinel = s[n];
  s[n] = '\x00';
  {
    const char * p_end = s + n + 1;
    const char * p;
    for (p = s; ; ) {
      size_t l = strlen(p);
      for (; ; ) {
        if (3 * l >= allocated - length) {
          size_t new_allocated = length + 3 * l + 1;
          if (new_allocated < 2 * allocated)
            new_allocated = 2 * allocated;
          if (new_allocated < 64)
            new_allocated = 64;
          char * new_result;
          if (result == resultbuf)
            new_result = (char *)malloc(new_allocated);
          else
            new_result = (char *)realloc(result, new_allocated);
          if (new_result != ((void *)0)) {
            allocated = new_allocated;
            result = new_result;
          }
        }
        (*__errno_location()) = 0;
        size_t k = strxfrm(result + length, p, allocated - length);
        if ((*__errno_location()) != 0)
          goto fail;
        if (k >= allocated - length) {
          size_t new_allocated = length + k + 1;
          if (new_allocated < 2 * allocated)
            new_allocated = 2 * allocated;
          if (new_allocated < 64)
            new_allocated = 64;
          char * new_result;
          if (result == resultbuf)
            new_result = (char *)malloc(new_allocated);
          else
            new_result = (char *)realloc(result, new_allocated);
          if (new_result == ((void *)0))
            goto out_of_memory_1;
          allocated = new_allocated;
          result = new_result;
        } else {
          length += k;
          break;
        }
      }
      p = p + l + 1;
      if (p == p_end)
        break;
      result[length] = '\x00';
      length++;
    }
  }
  if (result != resultbuf && length + 1 < allocated) {
    if ((length > 0 ? length : 1) <= *lengthp) {
      memcpy(resultbuf, result, length);
      free(result);
      result = resultbuf;
    } else {
      char * memory = (char *)realloc(result, length > 0 ? length : 1);
      if (memory != ((void *)0))
        result = memory;
    }
  }
  s[n] = orig_sentinel;
  *lengthp = length;
  return result;
  fail:
  if (result != resultbuf)
    free(result);
  s[n] = orig_sentinel;
  return ((void *)0);
  out_of_memory_1:
  if (result != resultbuf)
    free(result);
  s[n] = orig_sentinel;
  out_of_memory_2:
  (*__errno_location()) = 12;
  return ((void *)0);
}

c_tu_end sourceTU

end Libunistring.Lib.Amemxfrm
