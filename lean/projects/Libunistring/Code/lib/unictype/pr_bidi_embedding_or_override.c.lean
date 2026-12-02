import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnictype.PrBidiEmbeddingOrOverride

open C99

c_tu_begin sourceTU "lib/unictype/pr_bidi_embedding_or_override.c"

c_typedef unsigned int __uint32_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t ucs4_t;

c_enum {
  UC_BIDI_L,
  UC_BIDI_LRE,
  UC_BIDI_LRO,
  UC_BIDI_R,
  UC_BIDI_AL,
  UC_BIDI_RLE,
  UC_BIDI_RLO,
  UC_BIDI_PDF,
  UC_BIDI_EN,
  UC_BIDI_ES,
  UC_BIDI_ET,
  UC_BIDI_AN,
  UC_BIDI_CS,
  UC_BIDI_NSM,
  UC_BIDI_BN,
  UC_BIDI_B,
  UC_BIDI_S,
  UC_BIDI_WS,
  UC_BIDI_ON,
  UC_BIDI_LRI,
  UC_BIDI_RLI,
  UC_BIDI_FSI,
  UC_BIDI_PDI
};

c_pp "extern int uc_bidi_category(ucs4_t) __attribute__((const));"
c_proto extern int uc_bidi_category(ucs4_t uc);

c_typedef struct {
  _Bool (*test_fn)(ucs4_t);
} uc_property_t;

c_global extern const uc_property_t UC_PROPERTY_BIDI_EMBEDDING_OR_OVERRIDE;

c_pp "extern _Bool uc_is_property_bidi_embedding_or_override(ucs4_t) __attribute__((const));"
c_proto extern _Bool uc_is_property_bidi_embedding_or_override(ucs4_t uc);

c_fn _Bool uc_is_property_bidi_embedding_or_override(ucs4_t uc) {
  int category = uc_bidi_category(uc);
  return (category == UC_BIDI_LRE || category == UC_BIDI_LRO || category == UC_BIDI_RLE || category == UC_BIDI_RLO);
}

c_global const uc_property_t UC_PROPERTY_BIDI_EMBEDDING_OR_OVERRIDE = { &uc_is_property_bidi_embedding_or_override };

c_tu_end sourceTU

end Libunistring.LibUnictype.PrBidiEmbeddingOrOverride
