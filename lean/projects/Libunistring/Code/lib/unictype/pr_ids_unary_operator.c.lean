import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnictype.PrIdsUnaryOperator

open C99

c_tu_begin sourceTU "lib/unictype/pr_ids_unary_operator.c"

c_typedef unsigned int __uint32_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t ucs4_t;

c_typedef struct {
  _Bool (*test_fn)(ucs4_t);
} uc_property_t;

c_global extern const uc_property_t UC_PROPERTY_IDS_UNARY_OPERATOR;

c_pp "extern _Bool uc_is_property_ids_unary_operator(ucs4_t) __attribute__((const));"
c_proto extern _Bool uc_is_property_ids_unary_operator(ucs4_t uc);

c_fn _Bool uc_is_property_ids_unary_operator(ucs4_t uc) {
  return (uc >= 12286 && uc <= 12287);
}

c_global const uc_property_t UC_PROPERTY_IDS_UNARY_OPERATOR = { &uc_is_property_ids_unary_operator };

c_tu_end sourceTU

end Libunistring.LibUnictype.PrIdsUnaryOperator
