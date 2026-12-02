import C99
import Libunistring.Code.lib.unistr.«u32-check.c»
import Libunistring.Groups.Lib
import Libunistring.Groups.LibGlthread
import Libunistring.Groups.LibUnicase
import Libunistring.Groups.LibUniconv
import Libunistring.Groups.LibUnictype
import Libunistring.Groups.LibUnigbrk
import Libunistring.Groups.LibUnilbrk
import Libunistring.Groups.LibUnimetadata
import Libunistring.Groups.LibUniname
import Libunistring.Groups.LibUninorm
import Libunistring.Groups.LibUnistdio
import Libunistring.Groups.LibUnistr
import Libunistring.Groups.LibUniwbrk
import Libunistring.Groups.LibUniwidth

/-!
# GNU libunistring (`Libunistring`)

Complete pure-C translation of the pinned and patched GNU libunistring static archive
(`libunistring.a`, 592/592 translation units byte-identical). Safety and UTF-32 validation
correctness for `lib/unistr/u32-check.c` are proved in `Libunistring.Proof`.
-/

namespace Libunistring

def contractedFiles : List C99.TU := [Libunistring.U32Check.sourceTU]

def allFiles : List C99.TU :=
  contractedFiles ++
  Libunistring.Groups.Lib.files ++
  Libunistring.Groups.LibGlthread.files ++
  Libunistring.Groups.LibUnicase.files ++
  Libunistring.Groups.LibUniconv.files ++
  Libunistring.Groups.LibUnictype.files ++
  Libunistring.Groups.LibUnigbrk.files ++
  Libunistring.Groups.LibUnilbrk.files ++
  Libunistring.Groups.LibUnimetadata.files ++
  Libunistring.Groups.LibUniname.files ++
  Libunistring.Groups.LibUninorm.files ++
  Libunistring.Groups.LibUnistdio.files ++
  Libunistring.Groups.LibUnistr.files ++
  Libunistring.Groups.LibUniwbrk.files ++
  Libunistring.Groups.LibUniwidth.files

def allContracts : List (C99.FnContract Unit) := [Libunistring.U32Check.u32_check_contract]

end Libunistring
