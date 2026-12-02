import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnicase.U16Casefold

open C99

c_tu_begin sourceTU "lib/unicase/u16-casefold.c"


c_typedef unsigned long size_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_fwd struct unicode_normalization_form;

c_typedef const struct unicode_normalization_form * uninorm_t;

c_struct casing_prefix_context {
  uint32_t last_char_except_ignorable;
  uint32_t last_char_normal_or_above;
};

c_typedef struct casing_prefix_context casing_prefix_context_t;

c_global extern const casing_prefix_context_t unicase_empty_prefix_context;

c_struct casing_suffix_context {
  uint32_t first_char_except_ignorable;
  uint32_t bits;
};

c_typedef struct casing_suffix_context casing_suffix_context_t;

c_global extern const casing_suffix_context_t unicase_empty_suffix_context;

c_proto extern uint16_t * u16_casefold(const uint16_t * s, size_t n, const char * iso639_language, uninorm_t nf, uint16_t * resultbuf, size_t * lengthp);

c_proto extern uint16_t * u16_ct_casefold(const uint16_t * s, size_t n, casing_prefix_context_t prefix_context, casing_suffix_context_t suffix_context, const char * iso639_language, uninorm_t nf, uint16_t * resultbuf, size_t * lengthp);

c_fn uint16_t * u16_casefold(const uint16_t * s, size_t n, const char * iso639_language, uninorm_t nf, uint16_t * resultbuf, size_t * lengthp) {
  return u16_ct_casefold(s, n, unicase_empty_prefix_context, unicase_empty_suffix_context, iso639_language, nf, resultbuf, lengthp);
}

c_tu_end sourceTU

end Libunistring.LibUnicase.U16Casefold
