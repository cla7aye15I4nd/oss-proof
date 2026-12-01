import Nghttp3.Code.lib.«nghttp3_version.c»

namespace Nghttp3

def allFiles : List C99.TU := [Version.versionABI, Version.versionTU]
def allContracts : List (C99.FnContract Unit) := Version.versionTUContracts

end Nghttp3
