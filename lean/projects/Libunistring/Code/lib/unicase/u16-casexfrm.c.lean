import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnicase.U16Casexfrm

open C99

c_tu_begin sourceTU "lib/unicase/u16-casexfrm.c"


c_typedef unsigned long size_t;

c_typedef unsigned short __uint16_t;

c_typedef __uint16_t uint16_t;

c_fwd struct unicode_normalization_form;

c_typedef const struct unicode_normalization_form * uninorm_t;

c_proto extern uint16_t * u16_casefold(const uint16_t * s, size_t n, const char * iso639_language, uninorm_t nf, uint16_t * resultbuf, size_t * lengthp);

c_proto extern char * u16_casexfrm(const uint16_t * s, size_t n, const char * iso639_language, uninorm_t nf, char * resultbuf, size_t * lengthp);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_pp "extern void * realloc(void *, size_t) __attribute__((nothrow));"
c_proto extern void * realloc(void * __ptr, size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_proto extern const char * locale_charset(void);

c_enum iconv_ilseq_handler { iconveh_error, iconveh_question_mark, iconveh_escape_sequence, iconveh_replacement_character };

c_proto extern char * u16_conv_to_encoding(const char * tocode, enum iconv_ilseq_handler handler, const uint16_t * src, size_t srclen, size_t * offsets, char * resultbuf, size_t * lengthp);

c_proto extern char * libunistring_amemxfrm(char * s, size_t n, char * resultbuf, size_t * lengthp);

c_fn char * u16_casexfrm(const uint16_t * s, size_t n, const char * iso639_language, uninorm_t nf, char * resultbuf, size_t * lengthp) {
  uint16_t foldedsbuf[1024];
  size_t foldeds_length = (sizeof((foldedsbuf))) / (sizeof(uint16_t));
  uint16_t * foldeds = u16_casefold(s, n, iso639_language, nf, foldedsbuf, &foldeds_length);
  if (foldeds == ((void *)0))
    return ((void *)0);
  char convsbuf[2048];
  size_t convs_length = (sizeof((convsbuf))) - 1;
  char * convs = u16_conv_to_encoding(locale_charset(), iconveh_error, foldeds, foldeds_length, ((void *)0), convsbuf, &convs_length);
  if (convs == ((void *)0)) {
    if (foldeds != foldedsbuf) {
      int saved_errno = (*__errno_location());
      free(foldeds);
      (*__errno_location()) = saved_errno;
    }
    return ((void *)0);
  }
  if (foldeds != foldedsbuf)
    free(foldeds);
  if (convs != convsbuf) {
    char * memory = (char *)realloc(convs, convs_length + 1);
    if (memory == ((void *)0)) {
      free(convs);
      (*__errno_location()) = 12;
      return ((void *)0);
    }
    convs = memory;
  }
  char * result = libunistring_amemxfrm(convs, convs_length, resultbuf, lengthp);
  if (result == ((void *)0)) {
    if (convs != convsbuf) {
      int saved_errno = (*__errno_location());
      free(convs);
      (*__errno_location()) = saved_errno;
    }
    return ((void *)0);
  }
  if (convs != convsbuf)
    free(convs);
  return result;
}

c_tu_end sourceTU

end Libunistring.LibUnicase.U16Casexfrm
