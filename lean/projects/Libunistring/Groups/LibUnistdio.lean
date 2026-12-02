import Libunistring.Code.lib.unistdio.«u-printf-args.c»
import Libunistring.Code.lib.unistdio.«u16-asnprintf.c»
import Libunistring.Code.lib.unistdio.«u16-asprintf.c»
import Libunistring.Code.lib.unistdio.«u16-printf-parse.c»
import Libunistring.Code.lib.unistdio.«u16-snprintf.c»
import Libunistring.Code.lib.unistdio.«u16-sprintf.c»
import Libunistring.Code.lib.unistdio.«u16-u16-asnprintf.c»
import Libunistring.Code.lib.unistdio.«u16-u16-asprintf.c»
import Libunistring.Code.lib.unistdio.«u16-u16-snprintf.c»
import Libunistring.Code.lib.unistdio.«u16-u16-sprintf.c»
import Libunistring.Code.lib.unistdio.«u16-u16-vasnprintf.c»
import Libunistring.Code.lib.unistdio.«u16-u16-vasprintf.c»
import Libunistring.Code.lib.unistdio.«u16-u16-vsnprintf.c»
import Libunistring.Code.lib.unistdio.«u16-u16-vsprintf.c»
import Libunistring.Code.lib.unistdio.«u16-vasnprintf.c»
import Libunistring.Code.lib.unistdio.«u16-vasprintf.c»
import Libunistring.Code.lib.unistdio.«u16-vsnprintf.c»
import Libunistring.Code.lib.unistdio.«u16-vsprintf.c»
import Libunistring.Code.lib.unistdio.«u32-asnprintf.c»
import Libunistring.Code.lib.unistdio.«u32-asprintf.c»
import Libunistring.Code.lib.unistdio.«u32-printf-parse.c»
import Libunistring.Code.lib.unistdio.«u32-snprintf.c»
import Libunistring.Code.lib.unistdio.«u32-sprintf.c»
import Libunistring.Code.lib.unistdio.«u32-u32-asnprintf.c»
import Libunistring.Code.lib.unistdio.«u32-u32-asprintf.c»
import Libunistring.Code.lib.unistdio.«u32-u32-snprintf.c»
import Libunistring.Code.lib.unistdio.«u32-u32-sprintf.c»
import Libunistring.Code.lib.unistdio.«u32-u32-vasnprintf.c»
import Libunistring.Code.lib.unistdio.«u32-u32-vasprintf.c»
import Libunistring.Code.lib.unistdio.«u32-u32-vsnprintf.c»
import Libunistring.Code.lib.unistdio.«u32-u32-vsprintf.c»
import Libunistring.Code.lib.unistdio.«u32-vasnprintf.c»
import Libunistring.Code.lib.unistdio.«u32-vasprintf.c»
import Libunistring.Code.lib.unistdio.«u32-vsnprintf.c»
import Libunistring.Code.lib.unistdio.«u32-vsprintf.c»
import Libunistring.Code.lib.unistdio.«u8-asnprintf.c»
import Libunistring.Code.lib.unistdio.«u8-asprintf.c»
import Libunistring.Code.lib.unistdio.«u8-printf-parse.c»
import Libunistring.Code.lib.unistdio.«u8-snprintf.c»
import Libunistring.Code.lib.unistdio.«u8-sprintf.c»
import Libunistring.Code.lib.unistdio.«u8-u8-asnprintf.c»
import Libunistring.Code.lib.unistdio.«u8-u8-asprintf.c»
import Libunistring.Code.lib.unistdio.«u8-u8-snprintf.c»
import Libunistring.Code.lib.unistdio.«u8-u8-sprintf.c»
import Libunistring.Code.lib.unistdio.«u8-u8-vasnprintf.c»
import Libunistring.Code.lib.unistdio.«u8-u8-vasprintf.c»
import Libunistring.Code.lib.unistdio.«u8-u8-vsnprintf.c»
import Libunistring.Code.lib.unistdio.«u8-u8-vsprintf.c»
import Libunistring.Code.lib.unistdio.«u8-vasnprintf.c»
import Libunistring.Code.lib.unistdio.«u8-vasprintf.c»
import Libunistring.Code.lib.unistdio.«u8-vsnprintf.c»
import Libunistring.Code.lib.unistdio.«u8-vsprintf.c»
import Libunistring.Code.lib.unistdio.«ulc-asnprintf.c»
import Libunistring.Code.lib.unistdio.«ulc-asprintf.c»
import Libunistring.Code.lib.unistdio.«ulc-fprintf.c»
import Libunistring.Code.lib.unistdio.«ulc-printf-parse.c»
import Libunistring.Code.lib.unistdio.«ulc-snprintf.c»
import Libunistring.Code.lib.unistdio.«ulc-sprintf.c»
import Libunistring.Code.lib.unistdio.«ulc-vasnprintf.c»
import Libunistring.Code.lib.unistdio.«ulc-vasprintf.c»
import Libunistring.Code.lib.unistdio.«ulc-vfprintf.c»
import Libunistring.Code.lib.unistdio.«ulc-vsnprintf.c»
import Libunistring.Code.lib.unistdio.«ulc-vsprintf.c»

namespace Libunistring.Groups.LibUnistdio

def files : List C99.TU := [
  Libunistring.LibUnistdio.UPrintfArgs.sourceTU,
  Libunistring.LibUnistdio.U16Asnprintf.sourceTU,
  Libunistring.LibUnistdio.U16Asprintf.sourceTU,
  Libunistring.LibUnistdio.U16PrintfParse.sourceTU,
  Libunistring.LibUnistdio.U16Snprintf.sourceTU,
  Libunistring.LibUnistdio.U16Sprintf.sourceTU,
  Libunistring.LibUnistdio.U16U16Asnprintf.sourceTU,
  Libunistring.LibUnistdio.U16U16Asprintf.sourceTU,
  Libunistring.LibUnistdio.U16U16Snprintf.sourceTU,
  Libunistring.LibUnistdio.U16U16Sprintf.sourceTU,
  Libunistring.LibUnistdio.U16U16Vasnprintf.sourceTU,
  Libunistring.LibUnistdio.U16U16Vasprintf.sourceTU,
  Libunistring.LibUnistdio.U16U16Vsnprintf.sourceTU,
  Libunistring.LibUnistdio.U16U16Vsprintf.sourceTU,
  Libunistring.LibUnistdio.U16Vasnprintf.sourceTU,
  Libunistring.LibUnistdio.U16Vasprintf.sourceTU,
  Libunistring.LibUnistdio.U16Vsnprintf.sourceTU,
  Libunistring.LibUnistdio.U16Vsprintf.sourceTU,
  Libunistring.LibUnistdio.U32Asnprintf.sourceTU,
  Libunistring.LibUnistdio.U32Asprintf.sourceTU,
  Libunistring.LibUnistdio.U32PrintfParse.sourceTU,
  Libunistring.LibUnistdio.U32Snprintf.sourceTU,
  Libunistring.LibUnistdio.U32Sprintf.sourceTU,
  Libunistring.LibUnistdio.U32U32Asnprintf.sourceTU,
  Libunistring.LibUnistdio.U32U32Asprintf.sourceTU,
  Libunistring.LibUnistdio.U32U32Snprintf.sourceTU,
  Libunistring.LibUnistdio.U32U32Sprintf.sourceTU,
  Libunistring.LibUnistdio.U32U32Vasnprintf.sourceTU,
  Libunistring.LibUnistdio.U32U32Vasprintf.sourceTU,
  Libunistring.LibUnistdio.U32U32Vsnprintf.sourceTU,
  Libunistring.LibUnistdio.U32U32Vsprintf.sourceTU,
  Libunistring.LibUnistdio.U32Vasnprintf.sourceTU,
  Libunistring.LibUnistdio.U32Vasprintf.sourceTU,
  Libunistring.LibUnistdio.U32Vsnprintf.sourceTU,
  Libunistring.LibUnistdio.U32Vsprintf.sourceTU,
  Libunistring.LibUnistdio.U8Asnprintf.sourceTU,
  Libunistring.LibUnistdio.U8Asprintf.sourceTU,
  Libunistring.LibUnistdio.U8PrintfParse.sourceTU,
  Libunistring.LibUnistdio.U8Snprintf.sourceTU,
  Libunistring.LibUnistdio.U8Sprintf.sourceTU,
  Libunistring.LibUnistdio.U8U8Asnprintf.sourceTU,
  Libunistring.LibUnistdio.U8U8Asprintf.sourceTU,
  Libunistring.LibUnistdio.U8U8Snprintf.sourceTU,
  Libunistring.LibUnistdio.U8U8Sprintf.sourceTU,
  Libunistring.LibUnistdio.U8U8Vasnprintf.sourceTU,
  Libunistring.LibUnistdio.U8U8Vasprintf.sourceTU,
  Libunistring.LibUnistdio.U8U8Vsnprintf.sourceTU,
  Libunistring.LibUnistdio.U8U8Vsprintf.sourceTU,
  Libunistring.LibUnistdio.U8Vasnprintf.sourceTU,
  Libunistring.LibUnistdio.U8Vasprintf.sourceTU,
  Libunistring.LibUnistdio.U8Vsnprintf.sourceTU,
  Libunistring.LibUnistdio.U8Vsprintf.sourceTU,
  Libunistring.LibUnistdio.UlcAsnprintf.sourceTU,
  Libunistring.LibUnistdio.UlcAsprintf.sourceTU,
  Libunistring.LibUnistdio.UlcFprintf.sourceTU,
  Libunistring.LibUnistdio.UlcPrintfParse.sourceTU,
  Libunistring.LibUnistdio.UlcSnprintf.sourceTU,
  Libunistring.LibUnistdio.UlcSprintf.sourceTU,
  Libunistring.LibUnistdio.UlcVasnprintf.sourceTU,
  Libunistring.LibUnistdio.UlcVasprintf.sourceTU,
  Libunistring.LibUnistdio.UlcVfprintf.sourceTU,
  Libunistring.LibUnistdio.UlcVsnprintf.sourceTU,
  Libunistring.LibUnistdio.UlcVsprintf.sourceTU
]

end Libunistring.Groups.LibUnistdio
