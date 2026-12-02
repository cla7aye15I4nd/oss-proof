import Libunistring.Code.lib.uniconv.«u16-conv-from-enc.c»
import Libunistring.Code.lib.uniconv.«u16-conv-to-enc.c»
import Libunistring.Code.lib.uniconv.«u16-strconv-from-enc.c»
import Libunistring.Code.lib.uniconv.«u16-strconv-from-locale.c»
import Libunistring.Code.lib.uniconv.«u16-strconv-to-enc.c»
import Libunistring.Code.lib.uniconv.«u16-strconv-to-locale.c»
import Libunistring.Code.lib.uniconv.«u32-conv-from-enc.c»
import Libunistring.Code.lib.uniconv.«u32-conv-to-enc.c»
import Libunistring.Code.lib.uniconv.«u32-strconv-from-enc.c»
import Libunistring.Code.lib.uniconv.«u32-strconv-from-locale.c»
import Libunistring.Code.lib.uniconv.«u32-strconv-to-enc.c»
import Libunistring.Code.lib.uniconv.«u32-strconv-to-locale.c»
import Libunistring.Code.lib.uniconv.«u8-conv-from-enc.c»
import Libunistring.Code.lib.uniconv.«u8-conv-to-enc.c»
import Libunistring.Code.lib.uniconv.«u8-strconv-from-enc.c»
import Libunistring.Code.lib.uniconv.«u8-strconv-from-locale.c»
import Libunistring.Code.lib.uniconv.«u8-strconv-to-enc.c»
import Libunistring.Code.lib.uniconv.«u8-strconv-to-locale.c»

namespace Libunistring.Groups.LibUniconv

def files : List C99.TU := [
  Libunistring.LibUniconv.U16ConvFromEnc.sourceTU,
  Libunistring.LibUniconv.U16ConvToEnc.sourceTU,
  Libunistring.LibUniconv.U16StrconvFromEnc.sourceTU,
  Libunistring.LibUniconv.U16StrconvFromLocale.sourceTU,
  Libunistring.LibUniconv.U16StrconvToEnc.sourceTU,
  Libunistring.LibUniconv.U16StrconvToLocale.sourceTU,
  Libunistring.LibUniconv.U32ConvFromEnc.sourceTU,
  Libunistring.LibUniconv.U32ConvToEnc.sourceTU,
  Libunistring.LibUniconv.U32StrconvFromEnc.sourceTU,
  Libunistring.LibUniconv.U32StrconvFromLocale.sourceTU,
  Libunistring.LibUniconv.U32StrconvToEnc.sourceTU,
  Libunistring.LibUniconv.U32StrconvToLocale.sourceTU,
  Libunistring.LibUniconv.U8ConvFromEnc.sourceTU,
  Libunistring.LibUniconv.U8ConvToEnc.sourceTU,
  Libunistring.LibUniconv.U8StrconvFromEnc.sourceTU,
  Libunistring.LibUniconv.U8StrconvFromLocale.sourceTU,
  Libunistring.LibUniconv.U8StrconvToEnc.sourceTU,
  Libunistring.LibUniconv.U8StrconvToLocale.sourceTU
]

end Libunistring.Groups.LibUniconv
