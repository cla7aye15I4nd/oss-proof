import Nghttp3.Code.lib.«nghttp3_version.c»
import Nghttp3.Code.lib.«nghttp3_debug.c»
import Nghttp3.Code.lib.«nghttp3_err.c»
import Nghttp3.Code.lib.«nghttp3_vec.c»
import Nghttp3.Code.lib.«nghttp3_mem.c»

namespace Nghttp3

def allFiles : List C99.TU := [Version.versionABI, Version.versionTU, Debug.debugTU, Err.errTU, Vec.vecTU, Mem.memTU]
def allContracts : List (C99.FnContract Unit) :=
  Version.versionTUContracts ++ Debug.debugTUContracts ++ Err.errTUContracts ++ Vec.vecTUContracts ++
    Mem.memTUContracts

end Nghttp3
