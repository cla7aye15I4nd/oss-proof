import Brotli.Code.c.common.«context.c»
import Brotli.Code.c.common.«platform.c»
import Brotli.Code.c.dec.«dec_static_init.c»

namespace Brotli

def allFiles : List C99.TU := [Platform.platformTU, DecStaticInit.initTU, Context.contextTU]

def allContracts : List (C99.FnContract Unit) :=
  Platform.platformTUContracts ++ DecStaticInit.initTUContracts

end Brotli
