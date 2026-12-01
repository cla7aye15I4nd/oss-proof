import Libssh2.Code.src.«version.c»

namespace Libssh2

def allFiles : List C99.TU := [Version.versionABI, Version.versionTU]
def allContracts : List (C99.FnContract Unit) := Version.versionTUContracts

end Libssh2
