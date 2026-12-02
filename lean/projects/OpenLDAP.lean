import OpenLDAP.Code.libraries.liblutil.«hash.c»

namespace OpenLDAP

def allFiles : List C99.TU := [Hash.hashABI, Hash.hashTU]
def allContracts : List (C99.FnContract Unit) := Hash.hashTUContracts

end OpenLDAP
