import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnicase.U16IsCasefolded

open C99

c_tu_begin sourceTU "lib/unicase/u16-is-casefolded.c"


c_typedef unsigned long size_t;

c_typedef unsigned short __uint16_t;

c_typedef __uint16_t uint16_t;

c_fwd struct unicode_normalization_form;

c_typedef const struct unicode_normalization_form * uninorm_t;

c_proto extern uint16_t * u16_casefold(const uint16_t * s, size_t n, const char * iso639_language, uninorm_t nf, uint16_t * resultbuf, size_t * lengthp);

c_proto extern int u16_is_casefolded(const uint16_t * s, size_t n, const char * iso639_language, _Bool * resultp);

c_proto extern int libunistring_u16_is_invariant(const uint16_t * s, size_t n, uint16_t * (*mapping)(const uint16_t *, size_t, const char *, uninorm_t, uint16_t *, size_t *), const char * iso639_language, _Bool * resultp);

c_fn int u16_is_casefolded(const uint16_t * s, size_t n, const char * iso639_language, _Bool * resultp) {
  return libunistring_u16_is_invariant(s, n, u16_casefold, iso639_language, resultp);
}

c_tu_end sourceTU

end Libunistring.LibUnicase.U16IsCasefolded
