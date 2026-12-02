import Libunistring.Code.lib.unilbrk.«lbrktables.c»
import Libunistring.Code.lib.unilbrk.«u16-possible-linebreaks.c»
import Libunistring.Code.lib.unilbrk.«u16-width-linebreaks.c»
import Libunistring.Code.lib.unilbrk.«u32-possible-linebreaks.c»
import Libunistring.Code.lib.unilbrk.«u32-width-linebreaks.c»
import Libunistring.Code.lib.unilbrk.«u8-possible-linebreaks.c»
import Libunistring.Code.lib.unilbrk.«u8-width-linebreaks.c»
import Libunistring.Code.lib.unilbrk.«ulc-common.c»
import Libunistring.Code.lib.unilbrk.«ulc-possible-linebreaks.c»
import Libunistring.Code.lib.unilbrk.«ulc-width-linebreaks.c»

namespace Libunistring.Groups.LibUnilbrk

def files : List C99.TU := [
  Libunistring.LibUnilbrk.Lbrktables.sourceTU,
  Libunistring.LibUnilbrk.U16PossibleLinebreaks.sourceTU,
  Libunistring.LibUnilbrk.U16WidthLinebreaks.sourceTU,
  Libunistring.LibUnilbrk.U32PossibleLinebreaks.sourceTU,
  Libunistring.LibUnilbrk.U32WidthLinebreaks.sourceTU,
  Libunistring.LibUnilbrk.U8PossibleLinebreaks.sourceTU,
  Libunistring.LibUnilbrk.U8WidthLinebreaks.sourceTU,
  Libunistring.LibUnilbrk.UlcCommon.sourceTU,
  Libunistring.LibUnilbrk.UlcPossibleLinebreaks.sourceTU,
  Libunistring.LibUnilbrk.UlcWidthLinebreaks.sourceTU
]

end Libunistring.Groups.LibUnilbrk
