import C99.DSL
import Libunistring.Contract

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUninorm.DecomposingForm

open C99 Machine

c_spec_lib C99.Spec
c_spec_pred uninorm_ok [tags, m] := Libunistring.Spec.UninormOk
c_spec_pred uninorm_post [tags, m'] := Libunistring.Spec.UninormPost

c_tu_begin sourceTU "lib/uninorm/decomposing-form.c"

c_typedef unsigned int __uint32_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t ucs4_t;

c_fwd struct unicode_normalization_form;

c_typedef const struct unicode_normalization_form * uninorm_t;

c_pp "extern uninorm_t uninorm_decomposing_form(uninorm_t) __attribute__((pure));"
c_proto extern uninorm_t uninorm_decomposing_form(uninorm_t nf);

c_struct unicode_normalization_form {
  unsigned int description;
  int (*decomposer)(ucs4_t, ucs4_t *);
  ucs4_t (*composer)(ucs4_t, ucs4_t);
  const struct unicode_normalization_form * decomposing_variant;
};

c_fn uninorm_t uninorm_decomposing_form(uninorm_t nf)
  requires uninorm_ok(nf);
  ensures uninorm_post(nf, ret);
{
  return nf->decomposing_variant;
}

c_tu_end sourceTU

end Libunistring.LibUninorm.DecomposingForm
