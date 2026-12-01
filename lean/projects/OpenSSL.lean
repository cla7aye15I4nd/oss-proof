import OpenSSL.Code.crypto.aes.«aes_misc.c»

namespace OpenSSL

def allFiles : List C99.TU := [AesMisc.aesMiscTU]
def allContracts : List (C99.FnContract Unit) := AesMisc.aesMiscTUContracts

end OpenSSL
