import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnicase.EmptyPrefixContext

open C99

c_tu_begin sourceTU "lib/unicase/empty-prefix-context.c"

c_typedef unsigned int __uint32_t;

c_typedef __uint32_t uint32_t;

c_struct casing_prefix_context {
  uint32_t last_char_except_ignorable;
  uint32_t last_char_normal_or_above;
};

c_typedef struct casing_prefix_context casing_prefix_context_t;

c_global extern const casing_prefix_context_t unicase_empty_prefix_context;

c_global const casing_prefix_context_t unicase_empty_prefix_context = { 65533, 65533 };

c_tu_end sourceTU

end Libunistring.LibUnicase.EmptyPrefixContext
