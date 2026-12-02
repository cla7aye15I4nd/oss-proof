import C99.DSL
import Nghttp2.Contract

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Nghttp2.Lib.Extpri

open C99

c_spec_lib C99.Spec
c_spec_pred field_init [tags, m] := Nghttp2.Spec.FieldInit

c_tu_begin extpriTU "lib/nghttp2_extpri.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

c_struct nghttp2_extpri {
  uint32_t urgency;
  int inc;
};

c_typedef struct nghttp2_extpri nghttp2_extpri;

c_proto int nghttp2_extpri_parse_priority(nghttp2_extpri * extpri, const uint8_t * value, size_t len);

c_proto uint8_t nghttp2_extpri_to_uint8(const nghttp2_extpri * extpri);

c_proto void nghttp2_extpri_from_uint8(nghttp2_extpri * extpri, uint8_t u8extpri);

c_fn static inline size_t nghttp2_huff_estimate_decode_length(size_t len) {
  return len * 8 / 5;
}

c_proto int nghttp2_http_parse_priority(nghttp2_extpri * dest, const uint8_t * value, size_t valuelen);

c_fn uint8_t nghttp2_extpri_to_uint8(const nghttp2_extpri * extpri)
  requires field_init(extpri, lean("nghttp2_extpri"), lean("urgency")) &&
           field_init(extpri, lean("nghttp2_extpri"), lean("inc"));
  modifies nothing;
  ensures true;
{
  return (uint8_t)((uint32_t)extpri->inc << 7 | extpri->urgency);
}

c_fn void nghttp2_extpri_from_uint8(nghttp2_extpri * extpri, uint8_t u8extpri) {
  *extpri = (nghttp2_extpri){ ((uint32_t)((u8extpri) & ~128U)), (((u8extpri) & 128U) != 0) };
}

c_fn int nghttp2_extpri_parse_priority(nghttp2_extpri * extpri, const uint8_t * value, size_t len) {
  return nghttp2_http_parse_priority(extpri, value, len);
}

c_tu_end extpriTU

end Nghttp2.Lib.Extpri
