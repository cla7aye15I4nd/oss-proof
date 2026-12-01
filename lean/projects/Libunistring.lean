import C99
import Libunistring.Code.lib.unistr.«u32-check.c»

/-!
# GNU libunistring (`Libunistring`)

One maintained translation unit, `lib/unistr/u32-check.c`, from the pinned GNU libunistring
revision. Its object matches that revision's configured static archive byte for byte, and its
safety and UTF-32 validation contract is proved in `Libunistring.Proof`.
-/

namespace Libunistring

def allFiles : List C99.TU := [Libunistring.U32Check.sourceTU]

def allContracts : List (C99.FnContract Unit) := [Libunistring.U32Check.u32_check_contract]

end Libunistring
