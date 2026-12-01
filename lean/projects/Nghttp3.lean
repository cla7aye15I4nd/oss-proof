import Nghttp3.Code.lib.«nghttp3_version.c»
import Nghttp3.Code.lib.«nghttp3_debug.c»

namespace Nghttp3

def allFiles : List C99.TU := [Version.versionABI, Version.versionTU, Debug.debugTU]
def allContracts : List (C99.FnContract Unit) := Version.versionTUContracts ++ Debug.debugTUContracts

end Nghttp3
