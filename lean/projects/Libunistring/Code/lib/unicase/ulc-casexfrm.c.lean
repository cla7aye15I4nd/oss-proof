import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnicase.UlcCasexfrm

open C99

c_tu_begin sourceTU "lib/unicase/ulc-casexfrm.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef __uint8_t uint8_t;

c_fwd struct unicode_normalization_form;

c_typedef const struct unicode_normalization_form * uninorm_t;

c_proto extern char * u8_casexfrm(const uint8_t * s, size_t n, const char * iso639_language, uninorm_t nf, char * resultbuf, size_t * lengthp);

c_proto extern char * ulc_casexfrm(const char * s, size_t n, const char * iso639_language, uninorm_t nf, char * resultbuf, size_t * lengthp);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_enum iconv_ilseq_handler { iconveh_error, iconveh_question_mark, iconveh_escape_sequence, iconveh_replacement_character };

c_proto extern const char * locale_charset(void);

c_proto extern uint8_t * u8_conv_from_encoding(const char * fromcode, enum iconv_ilseq_handler handler, const char * src, size_t srclen, size_t * offsets, uint8_t * resultbuf, size_t * lengthp);

c_fn char * ulc_casexfrm(const char * s, size_t n, const char * iso639_language, uninorm_t nf, char * resultbuf, size_t * lengthp) {
  uint8_t convbuf[2048];
  size_t conv_length = (sizeof((convbuf))) / (sizeof(uint8_t));
  uint8_t * conv = u8_conv_from_encoding(locale_charset(), iconveh_error, s, n, ((void *)0), convbuf, &conv_length);
  if (conv == ((void *)0))
    return ((void *)0);
  char * result = u8_casexfrm(conv, conv_length, iso639_language, nf, resultbuf, lengthp);
  if (result == ((void *)0)) {
    if (conv != convbuf) {
      int saved_errno = (*__errno_location());
      free(conv);
      (*__errno_location()) = saved_errno;
    }
    return ((void *)0);
  }
  if (conv != convbuf)
    free(conv);
  return result;
}

c_tu_end sourceTU

end Libunistring.LibUnicase.UlcCasexfrm
