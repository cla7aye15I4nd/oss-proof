import Nghttp3.Code.lib.«nghttp3_version.c»
import Nghttp3.Code.lib.«nghttp3_debug.c»
import Nghttp3.Code.lib.«nghttp3_err.c»
import Nghttp3.Code.lib.«nghttp3_vec.c»
import Nghttp3.Code.lib.«nghttp3_mem.c»
import Nghttp3.Code.lib.«nghttp3_buf.c»
import Nghttp3.Code.lib.«nghttp3_range.c»
import Nghttp3.Code.lib.«nghttp3_opl.c»
import Nghttp3.Code.lib.«nghttp3_str.c»
import Nghttp3.Code.lib.«nghttp3_conv.c»

import Nghttp3.Code.lib.«nghttp3_balloc.c»
import Nghttp3.Code.lib.«nghttp3_callbacks.c»
import Nghttp3.Code.lib.«nghttp3_conn.c»
import Nghttp3.Code.lib.«nghttp3_frame.c»
import Nghttp3.Code.lib.«nghttp3_gaptr.c»
import Nghttp3.Code.lib.«nghttp3_http.c»
import Nghttp3.Code.lib.«nghttp3_idtr.c»
import Nghttp3.Code.lib.«nghttp3_ksl.c»
import Nghttp3.Code.lib.«nghttp3_map.c»
import Nghttp3.Code.lib.«nghttp3_objalloc.c»
import Nghttp3.Code.lib.«nghttp3_pq.c»
import Nghttp3.Code.lib.«nghttp3_qpack.c»
import Nghttp3.Code.lib.«nghttp3_qpack_huffman.c»
import Nghttp3.Code.lib.«nghttp3_qpack_huffman_data.c»
import Nghttp3.Code.lib.«nghttp3_ratelim.c»
import Nghttp3.Code.lib.«nghttp3_rcbuf.c»
import Nghttp3.Code.lib.«nghttp3_ringbuf.c»
import Nghttp3.Code.lib.«nghttp3_settings.c»
import Nghttp3.Code.lib.«nghttp3_stream.c»
import Nghttp3.Code.lib.«nghttp3_tnode.c»
import Nghttp3.Code.lib.«nghttp3_unreachable.c»
import Nghttp3.Code.lib.sfparse.«sfparse.c»

namespace Nghttp3

def contractedFiles : List C99.TU :=
  [Version.versionABI, Version.versionTU, Debug.debugTU, Err.errTU, Vec.vecTU, Mem.memTU, Buf.bufTU,
   Range.rangeABI, Range.rangeTU, Opl.oplABI, Opl.oplTU, Str.strABI, Str.strTU,
   Conv.convABI, Conv.convTU, Lib.Settings.settingsTU, Lib.Ringbuf.ringbufTU,
   Lib.Rcbuf.rcbufTU, Lib.Callbacks.callbacksTU, Lib.Ratelim.ratelimTU, Lib.Http.httpTU]

def allFiles : List C99.TU := contractedFiles ++ [
  Lib.Balloc.ballocTU, Lib.Conn.connTU,
  Lib.Frame.frameTU, Lib.Gaptr.gaptrTU, Lib.Idtr.idtrTU,
  Lib.Ksl.kslTU, Lib.Map.mapTU, Lib.Objalloc.objallocTU, Lib.Pq.pqTU,
  Lib.Qpack.qpackTU, Lib.QpackHuffman.qpackHuffmanTU, Lib.QpackHuffmanData.qpackHuffmanDataTU,
  Lib.Stream.streamTU,
  Lib.Tnode.tnodeTU, Lib.Unreachable.unreachableTU, Lib.Sfparse.sfparseTU
]

def allContracts : List (C99.FnContract Unit) :=
  Version.versionTUContracts ++ Debug.debugTUContracts ++ Err.errTUContracts ++ Vec.vecTUContracts ++
    Mem.memTUContracts ++ Buf.bufTUContracts ++ Range.rangeTUContracts ++ Opl.oplTUContracts ++
    Str.strTUContracts ++ Conv.convTUContracts ++ Lib.Settings.settingsTUContracts ++
    Lib.Callbacks.callbacksTUContracts ++ Lib.Ratelim.ratelimTUContracts ++
    Lib.Rcbuf.rcbufTUContracts ++ Lib.Http.httpTUContracts

end Nghttp3
