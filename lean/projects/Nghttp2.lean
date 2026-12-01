import Nghttp2.Code.lib.«nghttp2_version.c»

namespace Nghttp2

def allFiles : List C99.TU := [Version.versionABI, Version.versionTU]
def allContracts : List (C99.FnContract Unit) := Version.versionTUContracts

end Nghttp2
