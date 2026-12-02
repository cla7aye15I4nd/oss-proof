import Ngtcp2.Code.lib.«ngtcp2_version.c»

import Ngtcp2.Code.lib.«ngtcp2_acktr.c»
import Ngtcp2.Code.lib.«ngtcp2_addr.c»
import Ngtcp2.Code.lib.«ngtcp2_balloc.c»
import Ngtcp2.Code.lib.«ngtcp2_bbr.c»
import Ngtcp2.Code.lib.«ngtcp2_buf.c»
import Ngtcp2.Code.lib.«ngtcp2_callbacks.c»
import Ngtcp2.Code.lib.«ngtcp2_cc.c»
import Ngtcp2.Code.lib.«ngtcp2_cid.c»
import Ngtcp2.Code.lib.«ngtcp2_conn.c»
import Ngtcp2.Code.lib.«ngtcp2_conn_info.c»
import Ngtcp2.Code.lib.«ngtcp2_conv.c»
import Ngtcp2.Code.lib.«ngtcp2_crypto.c»
import Ngtcp2.Code.lib.«ngtcp2_dcidtr.c»
import Ngtcp2.Code.lib.«ngtcp2_err.c»
import Ngtcp2.Code.lib.«ngtcp2_fmt.c»
import Ngtcp2.Code.lib.«ngtcp2_frame_chain.c»
import Ngtcp2.Code.lib.«ngtcp2_gaptr.c»
import Ngtcp2.Code.lib.«ngtcp2_idtr.c»
import Ngtcp2.Code.lib.«ngtcp2_ksl.c»
import Ngtcp2.Code.lib.«ngtcp2_log.c»
import Ngtcp2.Code.lib.«ngtcp2_map.c»
import Ngtcp2.Code.lib.«ngtcp2_mem.c»
import Ngtcp2.Code.lib.«ngtcp2_objalloc.c»
import Ngtcp2.Code.lib.«ngtcp2_opl.c»
import Ngtcp2.Code.lib.«ngtcp2_path.c»
import Ngtcp2.Code.lib.«ngtcp2_pcg.c»
import Ngtcp2.Code.lib.«ngtcp2_pkt.c»
import Ngtcp2.Code.lib.«ngtcp2_pmtud.c»
import Ngtcp2.Code.lib.«ngtcp2_ppe.c»
import Ngtcp2.Code.lib.«ngtcp2_pq.c»
import Ngtcp2.Code.lib.«ngtcp2_pv.c»
import Ngtcp2.Code.lib.«ngtcp2_qlog.c»
import Ngtcp2.Code.lib.«ngtcp2_range.c»
import Ngtcp2.Code.lib.«ngtcp2_ratelim.c»
import Ngtcp2.Code.lib.«ngtcp2_ringbuf.c»
import Ngtcp2.Code.lib.«ngtcp2_rob.c»
import Ngtcp2.Code.lib.«ngtcp2_rst.c»
import Ngtcp2.Code.lib.«ngtcp2_rtb.c»
import Ngtcp2.Code.lib.«ngtcp2_settings.c»
import Ngtcp2.Code.lib.«ngtcp2_str.c»
import Ngtcp2.Code.lib.«ngtcp2_strm.c»
import Ngtcp2.Code.lib.«ngtcp2_transport_params.c»
import Ngtcp2.Code.lib.«ngtcp2_unreachable.c»
import Ngtcp2.Code.lib.«ngtcp2_vec.c»
import Ngtcp2.Code.lib.«ngtcp2_wf.c»

namespace Ngtcp2

def contractedFiles : List C99.TU := [Version.versionABI, Version.versionTU]

def allFiles : List C99.TU := contractedFiles ++
  [
   Acktr.sourceTU,
   Addr.sourceTU,
   Balloc.sourceTU,
   Bbr.sourceTU,
   Buf.sourceTU,
   Callbacks.sourceTU,
   Cc.sourceTU,
   Cid.sourceTU,
   Conn.sourceTU,
   ConnInfo.sourceTU,
   Conv.sourceTU,
   Crypto.sourceTU,
   Dcidtr.sourceTU,
   Err.sourceTU,
   Fmt.sourceTU,
   FrameChain.sourceTU,
   Gaptr.sourceTU,
   Idtr.sourceTU,
   Ksl.sourceTU,
   Log.sourceTU,
   Map.sourceTU,
   Mem.sourceTU,
   Objalloc.sourceTU,
   Opl.sourceTU,
   Path.sourceTU,
   Pcg.sourceTU,
   Pkt.sourceTU,
   Pmtud.sourceTU,
   Ppe.sourceTU,
   Pq.sourceTU,
   Pv.sourceTU,
   Qlog.sourceTU,
   Range.sourceTU,
   Ratelim.sourceTU,
   Ringbuf.sourceTU,
   Rob.sourceTU,
   Rst.sourceTU,
   Rtb.sourceTU,
   Settings.sourceTU,
   Str.sourceTU,
   Strm.sourceTU,
   TransportParams.sourceTU,
   Unreachable.sourceTU,
   Vec.sourceTU,
   Wf.sourceTU]

def allContracts : List (C99.FnContract Unit) := Version.versionTUContracts

end Ngtcp2
