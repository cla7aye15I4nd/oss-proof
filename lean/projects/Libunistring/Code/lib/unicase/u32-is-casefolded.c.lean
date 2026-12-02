import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnicase.U32IsCasefolded

open C99

c_tu_begin sourceTU "lib/unicase/u32-is-casefolded.c"


c_typedef unsigned long size_t;

c_typedef unsigned int __uint32_t;

c_typedef __uint32_t uint32_t;

c_fwd struct unicode_normalization_form;

c_typedef const struct unicode_normalization_form * uninorm_t;

c_proto extern uint32_t * u32_casefold(const uint32_t * s, size_t n, const char * iso639_language, uninorm_t nf, uint32_t * resultbuf, size_t * lengthp);

c_proto extern int u32_is_casefolded(const uint32_t * s, size_t n, const char * iso639_language, _Bool * resultp);

c_proto extern int libunistring_u32_is_invariant(const uint32_t * s, size_t n, uint32_t * (*mapping)(const uint32_t *, size_t, const char *, uninorm_t, uint32_t *, size_t *), const char * iso639_language, _Bool * resultp);

c_fn int u32_is_casefolded(const uint32_t * s, size_t n, const char * iso639_language, _Bool * resultp) {
  return libunistring_u32_is_invariant(s, n, u32_casefold, iso639_language, resultp);
}

c_tu_end sourceTU

end Libunistring.LibUnicase.U32IsCasefolded
