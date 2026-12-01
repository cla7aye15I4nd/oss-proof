import C99
import Libunistring.Code.lib.unistr.«u32-check.c»

/-!
# GNU libunistring (`Libunistring`)

One maintained translation unit, `lib/unistr/u32-check.c`, from the pinned GNU libunistring
revision. The object is compared against that revision's configured static archive. No memory
safety claim is made.
-/

namespace Libunistring

def allFiles : List C99.TU := [Libunistring.U32Check.sourceTU]

def allContracts : List (C99.FnContract Unit) := []

end Libunistring
