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
  Lib.Extpri.extpriTU, Lib.Stream.streamTU,
  Lib.Rcbuf.rcbufTU, Lib.Pq.pqTU, Lib.Queue.queueTU, Lib.Map.mapTU,
  Lib.HdHuffman.hdHuffmanTU, Lib.OutboundItem.outboundItemTU, Lib.Frame.frameTU,
  Lib.Mem.memTU, Lib.Buf.bufTU, Lib.Session.sessionTU, Lib.Submit.submitTU,
  Lib.Alpn.alpnTU, Lib.Helper.helperTU, Lib.Http.httpTU
]

def allFiles : List C99.TU := contractedFiles ++ [
  Lib.Hd.hdTU, Lib.HdHuffmanData.hdHuffmanDataTU,
  Lib.Time.timeTU, Lib.Sfparse.sfparseTU
]

def allContracts : List (C99.FnContract Unit) :=
  Version.versionTUContracts ++
  Lib.Debug.debugTUContracts ++
  Lib.Callbacks.callbacksTUContracts ++
  Lib.Option.optionTUContracts ++
  Lib.PrioritySpec.prioritySpecTUContracts ++
  Lib.Ratelim.ratelimTUContracts ++
  Lib.Extpri.extpriTUContracts ++
  Lib.Stream.streamTUContracts ++
  Lib.Rcbuf.rcbufTUContracts ++
  Lib.Pq.pqTUContracts ++
  Lib.Queue.queueTUContracts ++
  Lib.Map.mapTUContracts ++
  Lib.HdHuffman.hdHuffmanTUContracts ++
  Lib.OutboundItem.outboundItemTUContracts ++
  Lib.Frame.frameTUContracts ++
  Lib.Mem.memTUContracts ++
  Lib.Buf.bufTUContracts ++
  Lib.Session.sessionTUContracts ++
  Lib.Submit.submitTUContracts ++
  Lib.Helper.helperTUContracts ++
  Lib.Http.httpTUContracts

end Nghttp2
