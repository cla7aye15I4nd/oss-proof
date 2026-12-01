import Brotli.Code.c.common.«context.c»
import Brotli.Code.c.common.«platform.c»
import Brotli.Code.c.dec.«dec_static_init.c»

import Brotli.Code.c.common.«constants.c»
import Brotli.Code.c.dec.«prefix.c»
import Brotli.Code.c.enc.«command.c»
import Brotli.Code.c.enc.«enc_static_init.c»

namespace Brotli

def contractedFiles : List C99.TU := [Platform.platformTU, DecStaticInit.initTU, Context.contextTU]

def allFiles : List C99.TU := contractedFiles ++
  [Constants.constantsTU, Prefix.prefixTU, Command.commandTU, EncStaticInit.initTU]

def allContracts : List (C99.FnContract Unit) :=
  Platform.platformTUContracts ++ DecStaticInit.initTUContracts

end Brotli
