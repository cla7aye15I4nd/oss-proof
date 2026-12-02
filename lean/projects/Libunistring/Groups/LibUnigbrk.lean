import Libunistring.Code.lib.unigbrk.«u16-grapheme-breaks.c»
import Libunistring.Code.lib.unigbrk.«u16-grapheme-next.c»
import Libunistring.Code.lib.unigbrk.«u16-grapheme-prev.c»
import Libunistring.Code.lib.unigbrk.«u32-grapheme-breaks.c»
import Libunistring.Code.lib.unigbrk.«u32-grapheme-next.c»
import Libunistring.Code.lib.unigbrk.«u32-grapheme-prev.c»
import Libunistring.Code.lib.unigbrk.«u8-grapheme-breaks.c»
import Libunistring.Code.lib.unigbrk.«u8-grapheme-next.c»
import Libunistring.Code.lib.unigbrk.«u8-grapheme-prev.c»
import Libunistring.Code.lib.unigbrk.«uc-gbrk-prop.c»
import Libunistring.Code.lib.unigbrk.«uc-grapheme-breaks.c»
import Libunistring.Code.lib.unigbrk.«uc-is-grapheme-break.c»
import Libunistring.Code.lib.unigbrk.«ulc-grapheme-breaks.c»

namespace Libunistring.Groups.LibUnigbrk

def files : List C99.TU := [
  Libunistring.LibUnigbrk.U16GraphemeBreaks.sourceTU,
  Libunistring.LibUnigbrk.U16GraphemeNext.sourceTU,
  Libunistring.LibUnigbrk.U16GraphemePrev.sourceTU,
  Libunistring.LibUnigbrk.U32GraphemeBreaks.sourceTU,
  Libunistring.LibUnigbrk.U32GraphemeNext.sourceTU,
  Libunistring.LibUnigbrk.U32GraphemePrev.sourceTU,
  Libunistring.LibUnigbrk.U8GraphemeBreaks.sourceTU,
  Libunistring.LibUnigbrk.U8GraphemeNext.sourceTU,
  Libunistring.LibUnigbrk.U8GraphemePrev.sourceTU,
  Libunistring.LibUnigbrk.UcGbrkProp.sourceTU,
  Libunistring.LibUnigbrk.UcGraphemeBreaks.sourceTU,
  Libunistring.LibUnigbrk.UcIsGraphemeBreak.sourceTU,
  Libunistring.LibUnigbrk.UlcGraphemeBreaks.sourceTU
]

end Libunistring.Groups.LibUnigbrk
