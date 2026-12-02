import C99
import Libunistring.Contracted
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

namespace Libunistring

def contractedFiles : List C99.TU := Libunistring.Contracted.files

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

def allContracts : List (C99.FnContract Unit) := [
  Libunistring.U32Check.u32_check_contract,
  Libunistring.LibUnictype.SyCWhitespace.uc_is_c_whitespace_contract,
  Libunistring.LibUnictype.SyJavaWhitespace.uc_is_java_whitespace_contract,
  Libunistring.LibUnictype.BidiName.uc_bidi_class_name_contract,
  Libunistring.LibUnictype.BidiName.uc_bidi_category_name_contract,
  Libunistring.LibUnictype.BidiLongname.uc_bidi_class_long_name_contract,
  Libunistring.LibUnictype.IncbName.uc_indic_conjunct_break_name_contract,
  Libunistring.LibUnictype.JoiningtypeName.uc_joining_type_name_contract,
  Libunistring.LibUnictype.JoiningtypeLongname.uc_joining_type_long_name_contract,
  Libunistring.LibUninorm.DecomposingForm.uninorm_decomposing_form_contract,
  Libunistring.Lib.LocalenameUnsafe.libunistring_gl_locale_name_default_contract,
  Libunistring.LibUnistr.U32Mbsnlen.u32_mbsnlen_contract
]

end Libunistring
