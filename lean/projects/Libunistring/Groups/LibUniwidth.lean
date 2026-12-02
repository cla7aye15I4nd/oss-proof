import Libunistring.Code.lib.uniwidth.«u16-strwidth.c»
import Libunistring.Code.lib.uniwidth.«u16-width.c»
import Libunistring.Code.lib.uniwidth.«u32-strwidth.c»
import Libunistring.Code.lib.uniwidth.«u32-width.c»
import Libunistring.Code.lib.uniwidth.«u8-strwidth.c»
import Libunistring.Code.lib.uniwidth.«u8-width.c»
import Libunistring.Code.lib.uniwidth.«width.c»

namespace Libunistring.Groups.LibUniwidth

def files : List C99.TU := [
  Libunistring.LibUniwidth.U16Strwidth.sourceTU,
  Libunistring.LibUniwidth.U16Width.sourceTU,
  Libunistring.LibUniwidth.U32Strwidth.sourceTU,
  Libunistring.LibUniwidth.U32Width.sourceTU,
  Libunistring.LibUniwidth.U8Strwidth.sourceTU,
  Libunistring.LibUniwidth.U8Width.sourceTU,
  Libunistring.LibUniwidth.Width.sourceTU
]

end Libunistring.Groups.LibUniwidth
