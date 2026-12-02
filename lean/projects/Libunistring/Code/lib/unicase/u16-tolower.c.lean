import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnicase.U16Tolower

open C99

c_tu_begin sourceTU "lib/unicase/u16-tolower.c"


c_typedef unsigned long size_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t ucs4_t;

c_fwd struct unicode_normalization_form;

c_typedef const struct unicode_normalization_form * uninorm_t;

c_pp "extern ucs4_t uc_tolower(ucs4_t) __attribute__((const));"
c_proto extern ucs4_t uc_tolower(ucs4_t uc);

c_proto extern uint16_t * u16_tolower(const uint16_t * s, size_t n, const char * iso639_language, uninorm_t nf, uint16_t * resultbuf, size_t * lengthp);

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

c_proto extern uint16_t * libunistring_u16_casemap(const uint16_t * s, size_t n, casing_prefix_context_t prefix_context, casing_suffix_context_t suffix_context, const char * iso639_language, ucs4_t (*single_character_map)(ucs4_t), size_t offset_in_rule, uninorm_t nf, uint16_t * resultbuf, size_t * lengthp);

c_struct special_casing_rule {
  char code[3];
  unsigned int has_next : 1;
  int context : 7;
  char language[2];
  unsigned int upper[3];
  unsigned int lower[3];
  unsigned int title[3];
  unsigned int casefold[3];
};

c_fn uint16_t * u16_tolower(const uint16_t * s, size_t n, const char * iso639_language, uninorm_t nf, uint16_t * resultbuf, size_t * lengthp) {
  return libunistring_u16_casemap(s, n, unicase_empty_prefix_context, unicase_empty_suffix_context, iso639_language, uc_tolower, __builtin_offsetof(struct special_casing_rule, lower), nf, resultbuf, lengthp);
}

c_tu_end sourceTU

end Libunistring.LibUnicase.U16Tolower
