import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnicase.U8IsCasefolded

open C99

c_tu_begin sourceTU "lib/unicase/u8-is-casefolded.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef __uint8_t uint8_t;

c_fwd struct unicode_normalization_form;

c_typedef const struct unicode_normalization_form * uninorm_t;

c_proto extern uint8_t * u8_casefold(const uint8_t * s, size_t n, const char * iso639_language, uninorm_t nf, uint8_t * resultbuf, size_t * lengthp);

c_proto extern int u8_is_casefolded(const uint8_t * s, size_t n, const char * iso639_language, _Bool * resultp);

c_proto extern int libunistring_u8_is_invariant(const uint8_t * s, size_t n, uint8_t * (*mapping)(const uint8_t *, size_t, const char *, uninorm_t, uint8_t *, size_t *), const char * iso639_language, _Bool * resultp);

c_fn int u8_is_casefolded(const uint8_t * s, size_t n, const char * iso639_language, _Bool * resultp) {
  return libunistring_u8_is_invariant(s, n, u8_casefold, iso639_language, resultp);
}

c_tu_end sourceTU

end Libunistring.LibUnicase.U8IsCasefolded
