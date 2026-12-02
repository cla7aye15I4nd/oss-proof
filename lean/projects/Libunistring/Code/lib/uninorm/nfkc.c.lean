import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUninorm.Nfkc

open C99

c_tu_begin sourceTU "lib/uninorm/nfkc.c"

c_typedef unsigned int __uint32_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t ucs4_t;

c_pp "extern ucs4_t uc_composition(ucs4_t, ucs4_t) __attribute__((const));"
c_proto extern ucs4_t uc_composition(ucs4_t uc1, ucs4_t uc2);

c_fwd struct unicode_normalization_form;

c_global extern const struct unicode_normalization_form uninorm_nfkd;

c_global extern const struct unicode_normalization_form uninorm_nfkc;

c_struct unicode_normalization_form {
  unsigned int description;
  int (*decomposer)(ucs4_t, ucs4_t *);
  ucs4_t (*composer)(ucs4_t, ucs4_t);
  const struct unicode_normalization_form * decomposing_variant;
};

c_proto extern int libunistring_uc_compat_decomposition(ucs4_t uc, ucs4_t * decomposition);

c_global const struct unicode_normalization_form uninorm_nfkc = { (1 << 0) | (1 << 1), libunistring_uc_compat_decomposition, uc_composition, &uninorm_nfkd };

c_tu_end sourceTU

end Libunistring.LibUninorm.Nfkc
