import Ngtcp2.Code.lib.«ngtcp2_version.c»

namespace Ngtcp2

def allFiles : List C99.TU := [Version.versionABI, Version.versionTU]
def allContracts : List (C99.FnContract Unit) := Version.versionTUContracts

end Ngtcp2
