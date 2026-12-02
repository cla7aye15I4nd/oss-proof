import Nghttp2.Code.lib.«nghttp2_version.c»
import Nghttp2.Code.lib.«nghttp2_alpn.c»
import Nghttp2.Code.lib.«nghttp2_buf.c»
import Nghttp2.Code.lib.«nghttp2_callbacks.c»
import Nghttp2.Code.lib.«nghttp2_debug.c»
import Nghttp2.Code.lib.«nghttp2_extpri.c»
import Nghttp2.Code.lib.«nghttp2_frame.c»
import Nghttp2.Code.lib.«nghttp2_hd.c»
import Nghttp2.Code.lib.«nghttp2_hd_huffman.c»
import Nghttp2.Code.lib.«nghttp2_hd_huffman_data.c»
import Nghttp2.Code.lib.«nghttp2_helper.c»
import Nghttp2.Code.lib.«nghttp2_http.c»
import Nghttp2.Code.lib.«nghttp2_map.c»
import Nghttp2.Code.lib.«nghttp2_mem.c»
import Nghttp2.Code.lib.«nghttp2_option.c»
import Nghttp2.Code.lib.«nghttp2_outbound_item.c»
import Nghttp2.Code.lib.«nghttp2_pq.c»
import Nghttp2.Code.lib.«nghttp2_priority_spec.c»
import Nghttp2.Code.lib.«nghttp2_queue.c»
import Nghttp2.Code.lib.«nghttp2_ratelim.c»
import Nghttp2.Code.lib.«nghttp2_rcbuf.c»
import Nghttp2.Code.lib.«nghttp2_session.c»
import Nghttp2.Code.lib.«nghttp2_stream.c»
import Nghttp2.Code.lib.«nghttp2_submit.c»
import Nghttp2.Code.lib.«nghttp2_time.c»
import Nghttp2.Code.lib.«sfparse.c»

namespace Nghttp2

def contractedFiles : List C99.TU := [
  Version.versionABI, Version.versionTU,
  Lib.Debug.debugTU, Lib.Callbacks.callbacksTU, Lib.Option.optionTU,
  Lib.PrioritySpec.prioritySpecTU, Lib.Ratelim.ratelimTU,
  Lib.Extpri.extpriTU, Lib.Stream.streamTU
]

def allFiles : List C99.TU := contractedFiles ++ [
  Lib.Alpn.alpnTU, Lib.Buf.bufTU,
  Lib.Frame.frameTU, Lib.Hd.hdTU, Lib.HdHuffman.hdHuffmanTU,
  Lib.HdHuffmanData.hdHuffmanDataTU, Lib.Helper.helperTU, Lib.Http.httpTU, Lib.Map.mapTU,
  Lib.Mem.memTU, Lib.OutboundItem.outboundItemTU, Lib.Pq.pqTU,
  Lib.Queue.queueTU, Lib.Rcbuf.rcbufTU,
  Lib.Session.sessionTU, Lib.Submit.submitTU, Lib.Time.timeTU,
  Lib.Sfparse.sfparseTU
]

def allContracts : List (C99.FnContract Unit) :=
  Version.versionTUContracts ++
  Lib.Debug.debugTUContracts ++
  Lib.Callbacks.callbacksTUContracts ++
  Lib.Option.optionTUContracts ++
  Lib.PrioritySpec.prioritySpecTUContracts ++
  Lib.Ratelim.ratelimTUContracts ++
  Lib.Extpri.extpriTUContracts ++
  Lib.Stream.streamTUContracts

end Nghttp2
