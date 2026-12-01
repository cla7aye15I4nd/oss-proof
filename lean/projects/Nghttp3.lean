import Nghttp3.Code.lib.«nghttp3_version.c»
import Nghttp3.Code.lib.«nghttp3_debug.c»
import Nghttp3.Code.lib.«nghttp3_err.c»

namespace Nghttp3

def allFiles : List C99.TU := [Version.versionABI, Version.versionTU, Debug.debugTU, Err.errTU]
def allContracts : List (C99.FnContract Unit) :=
  Version.versionTUContracts ++ Debug.debugTUContracts ++ Err.errTUContracts

end Nghttp3
