import Curl.Code.lib.curlx.«nonblock.c»

namespace Curl

def allFiles : List C99.TU := [Nonblock.nonblockTU]
def allContracts : List (C99.FnContract Unit) := Nonblock.nonblockTUContracts

end Curl
