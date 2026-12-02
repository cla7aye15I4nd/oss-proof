import Zstd.Code.lib.common.«debug.c»
import Zstd.Code.lib.common.«threading.c»
import Zstd.Code.lib.common.«zstd_common.c»
import Zstd.Code.lib.common.«error_private.c»

namespace Zstd

def allFiles : List C99.TU := [Errors.errorsH, ErrorStrings.errorTU, Common.commonTU, Debug.debugTU, Threading.threadingTU]

def allContracts : List (C99.FnContract Unit) :=
  Common.commonTUContracts ++ ErrorStrings.errorTUContracts

end Zstd
