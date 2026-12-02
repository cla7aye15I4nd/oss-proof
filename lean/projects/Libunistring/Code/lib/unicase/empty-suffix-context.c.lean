import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnicase.EmptySuffixContext

open C99

c_tu_begin sourceTU "lib/unicase/empty-suffix-context.c"

c_typedef unsigned int __uint32_t;

c_typedef __uint32_t uint32_t;

c_struct casing_suffix_context {
  uint32_t first_char_except_ignorable;
  uint32_t bits;
};

c_typedef struct casing_suffix_context casing_suffix_context_t;

c_global extern const casing_suffix_context_t unicase_empty_suffix_context;

c_global const casing_suffix_context_t unicase_empty_suffix_context = { 65533, 0 };

c_tu_end sourceTU

end Libunistring.LibUnicase.EmptySuffixContext
