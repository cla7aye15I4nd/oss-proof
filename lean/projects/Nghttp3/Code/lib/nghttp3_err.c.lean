import Nghttp3.Code.lib.includes.nghttp3.«nghttp3.h»
import Nghttp3.Contract

/-! Error strings and classifications from nghttp3. Copyright 2019 nghttp3 contributors,
MIT license in `patches/NGHTTP3-LICENSE`. -/

namespace Nghttp3.Err

open C99 Machine

c_spec_lib C99.Spec
c_spec_pred error_text [m'] := Nghttp3.Spec.ErrorText
c_spec_pred quic_error [] := Nghttp3.Spec.QuicError
c_spec_pred fatal_error [] := Nghttp3.Spec.FatalError

c_tu_begin errTU "lib/nghttp3_err.c"
c_include "nghttp3/nghttp3.h"

c_fn const char * nghttp3_strerror(int liberr)
  requires true;
  ensures error_text(liberr, ret);
{
  switch (liberr) {
  case -101:
    return "ERR_INVALID_ARGUMENT";
  case -102:
    return "ERR_INVALID_STATE";
  case -103:
    return "ERR_WOULDBLOCK";
  case -104:
    return "ERR_STREAM_IN_USE";
  case -105:
    return "ERR_MALFORMED_HTTP_HEADER";
  case -106:
    return "ERR_REMOVE_HTTP_HEADER";
  case -107:
    return "ERR_MALFORMED_HTTP_MESSAGING";
  case -108:
    return "ERR_QPACK_FATAL";
  case -109:
    return "ERR_QPACK_HEADER_TOO_LARGE";
  case -110:
    return "ERR_STREAM_NOT_FOUND";
  case -111:
    return "ERR_CONN_CLOSING";
  case -112:
    return "ERR_STREAM_DATA_OVERFLOW";
  case -113:
    return "ERR_MAX_FIELD_SECTION_SIZE_EXCEEDED";
  case -401:
    return "ERR_QPACK_DECOMPRESSION_FAILED";
  case -402:
    return "ERR_QPACK_ENCODER_STREAM_ERROR";
  case -403:
    return "ERR_QPACK_DECODER_STREAM_ERROR";
  case -601:
    return "ERR_H3_FRAME_UNEXPECTED";
  case -602:
    return "ERR_H3_FRAME_ERROR";
  case -603:
    return "ERR_H3_MISSING_SETTINGS";
  case -604:
    return "ERR_H3_INTERNAL_ERROR";
  case -605:
    return "ERR_CLOSED_CRITICAL_STREAM";
  case -606:
    return "ERR_H3_GENERAL_PROTOCOL_ERROR";
  case -607:
    return "ERR_H3_ID_ERROR";
  case -608:
    return "ERR_H3_SETTINGS_ERROR";
  case -609:
    return "ERR_H3_STREAM_CREATION_ERROR";
  case -610:
    return "ERR_H3_EXCESSIVE_LOAD";
  case -901:
    return "ERR_NOMEM";
  case -902:
    return "ERR_CALLBACK_FAILURE";
  default:
    return "(unknown)";
  }
}

c_fn uint64_t nghttp3_err_infer_quic_app_error_code(int liberr)
  requires true;
  ensures quic_error(liberr, ret);
{
  switch (liberr) {
  case 0:
    return 256;
  case -401:
    return 512;
  case -402:
    return 513;
  case -403:
    return 514;
  case -601:
    return 261;
  case -602:
    return 262;
  case -603:
    return 266;
  case -604:
  case -901:
  case -902:
  case -108:
  case -109:
  case -112:
    return 258;
  case -605:
    return 260;
  case -606:
    return 257;
  case -607:
    return 264;
  case -608:
    return 265;
  case -609:
    return 259;
  case -610:
    return 263;
  case -105:
  case -107:
    return 270;
  default:
    return 257;
  }
}

c_fn int nghttp3_err_is_fatal(int liberr)
  requires true;
  ensures fatal_error(liberr, ret);
{
  return liberr < -900;
}

c_tu_end errTU

end Nghttp3.Err
