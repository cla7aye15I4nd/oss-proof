import C99
import Libunistring.Code.lib.unistr.«u32-check.c»
import Libunistring.Code.lib.unictype.«sy_c_whitespace.c»
import Libunistring.Code.lib.unictype.«sy_java_whitespace.c»
import Libunistring.Code.lib.unictype.«bidi_name.c»
import Libunistring.Code.lib.unictype.«bidi_longname.c»
import Libunistring.Code.lib.unictype.«incb_name.c»
import Libunistring.Code.lib.unictype.«joiningtype_name.c»
import Libunistring.Code.lib.unictype.«joiningtype_longname.c»
import Libunistring.Code.lib.uninorm.«decomposing-form.c»
import Libunistring.Code.lib.«localename-unsafe.c»
import Libunistring.Code.lib.unistr.«u32-mbsnlen.c»

namespace Libunistring.Contracted

def files : List C99.TU := [
  Libunistring.U32Check.sourceTU,
  Libunistring.LibUnictype.SyCWhitespace.sourceTU,
  Libunistring.LibUnictype.SyJavaWhitespace.sourceTU,
  Libunistring.LibUnictype.BidiName.sourceTU,
  Libunistring.LibUnictype.BidiLongname.sourceTU,
  Libunistring.LibUnictype.IncbName.sourceTU,
  Libunistring.LibUnictype.JoiningtypeName.sourceTU,
  Libunistring.LibUnictype.JoiningtypeLongname.sourceTU,
  Libunistring.LibUninorm.DecomposingForm.sourceTU,
  Libunistring.Lib.LocalenameUnsafe.sourceTU,
  Libunistring.LibUnistr.U32Mbsnlen.sourceTU
]

def contracts : List (C99.FnContract Unit) :=
  [Libunistring.U32Check.u32_check_contract] ++
  Libunistring.LibUnictype.SyCWhitespace.sourceTUContracts ++
  Libunistring.LibUnictype.SyJavaWhitespace.sourceTUContracts ++
  Libunistring.LibUnictype.BidiName.sourceTUContracts ++
  Libunistring.LibUnictype.BidiLongname.sourceTUContracts ++
  Libunistring.LibUnictype.IncbName.sourceTUContracts ++
  Libunistring.LibUnictype.JoiningtypeName.sourceTUContracts ++
  Libunistring.LibUnictype.JoiningtypeLongname.sourceTUContracts ++
  Libunistring.LibUninorm.DecomposingForm.sourceTUContracts ++
  Libunistring.Lib.LocalenameUnsafe.sourceTUContracts ++
  Libunistring.LibUnistr.U32Mbsnlen.sourceTUContracts

end Libunistring.Contracted
