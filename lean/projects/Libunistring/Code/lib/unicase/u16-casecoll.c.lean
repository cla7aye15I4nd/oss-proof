import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnicase.U16Casecoll

open C99

c_tu_begin sourceTU "lib/unicase/u16-casecoll.c"


c_typedef unsigned long size_t;

c_typedef unsigned short __uint16_t;

c_typedef __uint16_t uint16_t;

c_fwd struct unicode_normalization_form;

c_typedef const struct unicode_normalization_form * uninorm_t;

c_proto extern char * u16_casexfrm(const uint16_t * s, size_t n, const char * iso639_language, uninorm_t nf, char * resultbuf, size_t * lengthp);

c_proto extern int u16_casecoll(const uint16_t * s1, size_t n1, const uint16_t * s2, size_t n2, const char * iso639_language, uninorm_t nf, int * resultp);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_pp "extern int libunistring_memcmp2(const char *, size_t, const char *, size_t) __attribute__((pure));"
c_proto extern int libunistring_memcmp2(const char * s1, size_t n1, const char * s2, size_t n2);

c_fn int u16_casecoll(const uint16_t * s1, size_t n1, const uint16_t * s2, size_t n2, const char * iso639_language, uninorm_t nf, int * resultp) {
  char buf1[2048];
  size_t transformed1_length = (sizeof((buf1)));
  char * transformed1 = u16_casexfrm(s1, n1, iso639_language, nf, buf1, &transformed1_length);
  if (transformed1 == ((void *)0))
    return -1;
  char buf2[2048];
  size_t transformed2_length = (sizeof((buf2)));
  char * transformed2 = u16_casexfrm(s2, n2, iso639_language, nf, buf2, &transformed2_length);
  if (transformed2 == ((void *)0)) {
    if (transformed1 != buf1) {
      int saved_errno = (*__errno_location());
      free(transformed1);
      (*__errno_location()) = saved_errno;
    }
    return -1;
  }
  int cmp = libunistring_memcmp2(transformed1, transformed1_length, transformed2, transformed2_length);
  if (cmp < 0)
    cmp = -1;
  else
    if (cmp > 0)
      cmp = 1;
  if (transformed2 != buf2)
    free(transformed2);
  if (transformed1 != buf1)
    free(transformed1);
  *resultp = cmp;
  return 0;
}

c_tu_end sourceTU

end Libunistring.LibUnicase.U16Casecoll
