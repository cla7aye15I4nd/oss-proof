import Libunistring.Code.lib.uniwbrk.«u16-wordbreaks.c»
import Libunistring.Code.lib.uniwbrk.«u32-wordbreaks.c»
import Libunistring.Code.lib.uniwbrk.«u8-wordbreaks.c»
import Libunistring.Code.lib.uniwbrk.«ulc-wordbreaks.c»
import Libunistring.Code.lib.uniwbrk.«wbrktable.c»
import Libunistring.Code.lib.uniwbrk.«wordbreak-property.c»

namespace Libunistring.Groups.LibUniwbrk

def files : List C99.TU := [
  Libunistring.LibUniwbrk.U16Wordbreaks.sourceTU,
  Libunistring.LibUniwbrk.U32Wordbreaks.sourceTU,
  Libunistring.LibUniwbrk.U8Wordbreaks.sourceTU,
  Libunistring.LibUniwbrk.UlcWordbreaks.sourceTU,
  Libunistring.LibUniwbrk.Wbrktable.sourceTU,
  Libunistring.LibUniwbrk.WordbreakProperty.sourceTU
]

end Libunistring.Groups.LibUniwbrk
