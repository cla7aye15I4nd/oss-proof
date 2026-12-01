import Libidn2.Code.lib.«free.c»

namespace Libidn2

def allFiles : List C99.TU := [Free.freeTU]
def allContracts : List (C99.FnContract Unit) := Free.freeTUContracts

end Libidn2
