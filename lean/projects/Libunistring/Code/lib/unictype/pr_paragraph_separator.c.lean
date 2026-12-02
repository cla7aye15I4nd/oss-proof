import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnictype.PrParagraphSeparator

open C99

c_tu_begin sourceTU "lib/unictype/pr_paragraph_separator.c"

c_typedef unsigned int __uint32_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t ucs4_t;

c_typedef struct {
  _Bool (*test_fn)(ucs4_t);
} uc_property_t;

c_global extern const uc_property_t UC_PROPERTY_PARAGRAPH_SEPARATOR;

c_pp "extern _Bool uc_is_property_paragraph_separator(ucs4_t) __attribute__((const));"
c_proto extern _Bool uc_is_property_paragraph_separator(ucs4_t uc);

c_fn _Bool uc_is_property_paragraph_separator(ucs4_t uc) {
  return (uc == 8233);
}

c_global const uc_property_t UC_PROPERTY_PARAGRAPH_SEPARATOR = { &uc_is_property_paragraph_separator };

c_tu_end sourceTU

end Libunistring.LibUnictype.PrParagraphSeparator
