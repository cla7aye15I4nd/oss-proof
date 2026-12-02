import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUninorm.Nfkd

open C99

c_tu_begin sourceTU "lib/uninorm/nfkd.c"

c_typedef unsigned int __uint32_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t ucs4_t;

c_fwd struct unicode_normalization_form;

c_global extern const struct unicode_normalization_form uninorm_nfkd;

c_struct unicode_normalization_form {
  unsigned int description;
  int (*decomposer)(ucs4_t, ucs4_t *);
  ucs4_t (*composer)(ucs4_t, ucs4_t);
  const struct unicode_normalization_form * decomposing_variant;
};

c_proto extern int libunistring_uc_compat_decomposition(ucs4_t uc, ucs4_t * decomposition);

c_global const struct unicode_normalization_form uninorm_nfkd = { (1 << 0), libunistring_uc_compat_decomposition, ((void *)0), &uninorm_nfkd };

c_tu_end sourceTU

end Libunistring.LibUninorm.Nfkd
