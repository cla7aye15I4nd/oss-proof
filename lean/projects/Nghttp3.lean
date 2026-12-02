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

namespace Nghttp3

def allFiles : List C99.TU :=
  [Version.versionABI, Version.versionTU, Debug.debugTU, Err.errTU, Vec.vecTU, Mem.memTU, Buf.bufTU,
   Range.rangeABI, Range.rangeTU, Opl.oplABI, Opl.oplTU, Str.strABI, Str.strTU,
   Conv.convABI, Conv.convTU]
def allContracts : List (C99.FnContract Unit) :=
  Version.versionTUContracts ++ Debug.debugTUContracts ++ Err.errTUContracts ++ Vec.vecTUContracts ++
    Mem.memTUContracts ++ Buf.bufTUContracts ++ Conv.convTUContracts

end Nghttp3
