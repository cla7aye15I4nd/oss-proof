import OpenSSL.Code.crypto.aes.«aes_misc.c»

import OpenSSL.Units.Crypto01
import OpenSSL.Units.Crypto02
import OpenSSL.Units.Crypto03
import OpenSSL.Units.Crypto04
import OpenSSL.Units.Crypto05
import OpenSSL.Units.Crypto06
import OpenSSL.Units.Crypto07
import OpenSSL.Units.Crypto08
import OpenSSL.Units.Providers01
import OpenSSL.Units.Providers02
import OpenSSL.Units.Ssl

namespace OpenSSL

def contractedFiles : List C99.TU := [AesMisc.aesMiscTU]

def allFiles : List C99.TU :=
  contractedFiles ++
  Units.Crypto01.files ++
  Units.Crypto02.files ++
  Units.Crypto03.files ++
  Units.Crypto04.files ++
  Units.Crypto05.files ++
  Units.Crypto06.files ++
  Units.Crypto07.files ++
  Units.Crypto08.files ++
  Units.Providers01.files ++
  Units.Providers02.files ++
  Units.Ssl.files

def allContracts : List (C99.FnContract Unit) := AesMisc.aesMiscTUContracts

end OpenSSL
