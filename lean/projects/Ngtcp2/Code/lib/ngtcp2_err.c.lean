import C99.DSL
import Ngtcp2.Contract

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Ngtcp2.Err

open C99 Machine

c_spec_lib C99.Spec

c_tu_begin sourceTU "lib/ngtcp2_err.c"

c_typedef unsigned long __uint64_t;

c_typedef __uint64_t uint64_t;

c_proto const char * ngtcp2_strerror(int liberr);

c_proto int ngtcp2_err_is_fatal(int liberr);

c_proto uint64_t ngtcp2_err_infer_quic_transport_error_code(int liberr);

c_fn const char * ngtcp2_strerror(int liberr)
  requires true;
  ensures cstring(ret);
{
  switch (liberr) {
  case 0:
    return "NO_ERROR";
  case -201:
    return "ERR_INVALID_ARGUMENT";
  case -202:
    return "ERR_NOBUF";
  case -203:
    return "ERR_PROTO";
  case -204:
    return "ERR_INVALID_STATE";
  case -205:
    return "ERR_ACK_FRAME";
  case -206:
    return "ERR_STREAM_ID_BLOCKED";
  case -207:
    return "ERR_STREAM_IN_USE";
  case -208:
    return "ERR_STREAM_DATA_BLOCKED";
  case -209:
    return "ERR_FLOW_CONTROL";
  case -210:
    return "ERR_CONNECTION_ID_LIMIT";
  case -211:
    return "ERR_STREAM_LIMIT";
  case -212:
    return "ERR_FINAL_SIZE";
  case -213:
    return "ERR_CRYPTO";
  case -214:
    return "ERR_PKT_NUM_EXHAUSTED";
  case -501:
    return "ERR_NOMEM";
  case -215:
    return "ERR_REQUIRED_TRANSPORT_PARAM";
  case -216:
    return "ERR_MALFORMED_TRANSPORT_PARAM";
  case -217:
    return "ERR_FRAME_ENCODING";
  case -218:
    return "ERR_DECRYPT";
  case -219:
    return "ERR_STREAM_SHUT_WR";
  case -220:
    return "ERR_STREAM_NOT_FOUND";
  case -221:
    return "ERR_STREAM_STATE";
  case -222:
    return "ERR_RECV_VERSION_NEGOTIATION";
  case -223:
    return "ERR_CLOSING";
  case -224:
    return "ERR_DRAINING";
  case -225:
    return "ERR_TRANSPORT_PARAM";
  case -226:
    return "ERR_DISCARD_PKT";
  case -227:
    return "ERR_CONN_ID_BLOCKED";
  case -502:
    return "ERR_CALLBACK_FAILURE";
  case -503:
    return "ERR_EXCESSIVE_LOAD";
  case -228:
    return "ERR_INTERNAL";
  case -229:
    return "ERR_CRYPTO_BUFFER_EXCEEDED";
  case -230:
    return "ERR_WRITE_MORE";
  case -231:
    return "ERR_RETRY";
  case -232:
    return "ERR_DROP_CONN";
  case -233:
    return "ERR_AEAD_LIMIT_REACHED";
  case -234:
    return "ERR_NO_VIABLE_PATH";
  case -235:
    return "ERR_VERSION_NEGOTIATION";
  case -236:
    return "ERR_HANDSHAKE_TIMEOUT";
  case -237:
    return "ERR_VERSION_NEGOTIATION_FAILURE";
  case -238:
    return "ERR_IDLE_CLOSE";
  default:
    return "(unknown)";
  }
}

c_fn int ngtcp2_err_is_fatal(int liberr)
  requires true;
  ensures true;
{
  return liberr < -500;
}

c_fn uint64_t ngtcp2_err_infer_quic_transport_error_code(int liberr)
  requires true;
  ensures true;
{
  switch (liberr) {
  case 0:
    return 0U;
  case -205:
  case -217:
    return 7U;
  case -209:
    return 3U;
  case -210:
    return 9U;
  case -211:
    return 4U;
  case -212:
    return 6U;
  case -215:
  case -216:
  case -225:
    return 8U;
  case -201:
  case -501:
  case -502:
  case -503:
  case -236:
  case -214:
  case -228:
    return 1U;
  case -221:
    return 5U;
  case -229:
    return 13U;
  case -233:
    return 15U;
  case -234:
    return 16U;
  case -237:
    return 17;
  default:
    return 10U;
  }
}

c_tu_end sourceTU

end Ngtcp2.Err
