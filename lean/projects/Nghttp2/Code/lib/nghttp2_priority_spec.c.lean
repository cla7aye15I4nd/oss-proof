import C99.DSL
import Nghttp2.Contract

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Nghttp2.Lib.PrioritySpec

open C99

c_spec_lib C99.Spec
c_spec_pred pri_spec_cell [owned, m] := Nghttp2.Spec.PriSpecCell
c_spec_pred pri_spec_weight_clamped [m'] := Nghttp2.Spec.PriSpecWeightClamped

c_tu_begin prioritySpecTU "lib/nghttp2_priority_spec.c"

c_typedef unsigned char __uint8_t;

c_typedef int __int32_t;

c_typedef __int32_t int32_t;

c_typedef __uint8_t uint8_t;

c_typedef struct {
  int32_t stream_id;
  int32_t weight;
  uint8_t exclusive;
} nghttp2_priority_spec;

c_proto void nghttp2_priority_spec_init(nghttp2_priority_spec * pri_spec, int32_t stream_id, int32_t weight, int exclusive);

c_proto void nghttp2_priority_spec_default_init(nghttp2_priority_spec * pri_spec);

c_proto int nghttp2_priority_spec_check_default(const nghttp2_priority_spec * pri_spec);

c_proto void nghttp2_priority_spec_normalize_weight(nghttp2_priority_spec * pri_spec);

c_fn void nghttp2_priority_spec_init(nghttp2_priority_spec * pri_spec, int32_t stream_id, int32_t weight, int exclusive) {
  *pri_spec = (nghttp2_priority_spec){ stream_id, weight, exclusive != 0 };
}

c_fn void nghttp2_priority_spec_default_init(nghttp2_priority_spec * pri_spec) {
  *pri_spec = (nghttp2_priority_spec){ 0, 16, 0 };
}

c_fn int nghttp2_priority_spec_check_default(const nghttp2_priority_spec * pri_spec)
  requires pri_spec_cell(pri_spec, lean(false));
  modifies nothing;
  ensures ret == 0 || ret == 1;
{
  return pri_spec->stream_id == 0 && pri_spec->weight == 16 && pri_spec->exclusive == 0;
}

c_fn void nghttp2_priority_spec_normalize_weight(nghttp2_priority_spec * pri_spec)
  requires pri_spec_cell(pri_spec, lean(true));
  modifies pri_spec;
  ensures pri_spec_weight_clamped(pri_spec);
{
  if (pri_spec->weight < 1) {
    pri_spec->weight = 1;
  } else
    if (pri_spec->weight > 256) {
      pri_spec->weight = 256;
    }
}

c_tu_end prioritySpecTU

end Nghttp2.Lib.PrioritySpec
