import Libunistring.Code.lib.«amemxfrm.c»
import Libunistring.Code.lib.«c-ctype.c»
import Libunistring.Code.lib.«c-strcasecmp.c»
import Libunistring.Code.lib.«c32isalnum.c»
import Libunistring.Code.lib.«c32isalpha.c»
import Libunistring.Code.lib.«c32isblank.c»
import Libunistring.Code.lib.«c32iscntrl.c»
import Libunistring.Code.lib.«c32isdigit.c»
import Libunistring.Code.lib.«c32isgraph.c»
import Libunistring.Code.lib.«c32islower.c»
import Libunistring.Code.lib.«c32isprint.c»
import Libunistring.Code.lib.«c32ispunct.c»
import Libunistring.Code.lib.«c32isspace.c»
import Libunistring.Code.lib.«c32isupper.c»
import Libunistring.Code.lib.«c32isxdigit.c»
import Libunistring.Code.lib.«c32tolower.c»
import Libunistring.Code.lib.«c32width.c»
import Libunistring.Code.lib.«float.c»
import Libunistring.Code.lib.«fseterr.c»
import Libunistring.Code.lib.«getlocalename_l-unsafe.c»
import Libunistring.Code.lib.«hard-locale.c»
import Libunistring.Code.lib.«localcharset.c»
import Libunistring.Code.lib.«localename-environ.c»
import Libunistring.Code.lib.«localename-table.c»
import Libunistring.Code.lib.«localename-unsafe.c»
import Libunistring.Code.lib.«localename.c»
import Libunistring.Code.lib.«malloca.c»
import Libunistring.Code.lib.«math.c»
import Libunistring.Code.lib.«mbchar.c»
import Libunistring.Code.lib.«mbiter-aux.c»
import Libunistring.Code.lib.«mbiterf.c»
import Libunistring.Code.lib.«mbrtoc32.c»
import Libunistring.Code.lib.«mbrtowc.c»
import Libunistring.Code.lib.«mbsnlen.c»
import Libunistring.Code.lib.«mbszero.c»
import Libunistring.Code.lib.«memcmp2.c»
import Libunistring.Code.lib.«memeq.c»
import Libunistring.Code.lib.«printf-frexp.c»
import Libunistring.Code.lib.«printf-frexpl.c»
import Libunistring.Code.lib.«setlocale_null-unlocked.c»
import Libunistring.Code.lib.«setlocale_null.c»
import Libunistring.Code.lib.«stdc_rotate_left.c»
import Libunistring.Code.lib.«stdlib.c»
import Libunistring.Code.lib.«streq.c»
import Libunistring.Code.lib.«striconveh.c»
import Libunistring.Code.lib.«striconveha.c»
import Libunistring.Code.lib.«strnul.c»
import Libunistring.Code.lib.«thread-optim.c»
import Libunistring.Code.lib.«unistd.c»
import Libunistring.Code.lib.«version.c»
import Libunistring.Code.lib.«wctype-h.c»
import Libunistring.Code.lib.«xsize.c»

namespace Libunistring.Groups.Lib

def files : List C99.TU := [
  Libunistring.Lib.Amemxfrm.sourceTU,
  Libunistring.Lib.CCtype.sourceTU,
  Libunistring.Lib.CStrcasecmp.sourceTU,
  Libunistring.Lib.C32isalnum.sourceTU,
  Libunistring.Lib.C32isalpha.sourceTU,
  Libunistring.Lib.C32isblank.sourceTU,
  Libunistring.Lib.C32iscntrl.sourceTU,
  Libunistring.Lib.C32isdigit.sourceTU,
  Libunistring.Lib.C32isgraph.sourceTU,
  Libunistring.Lib.C32islower.sourceTU,
  Libunistring.Lib.C32isprint.sourceTU,
  Libunistring.Lib.C32ispunct.sourceTU,
  Libunistring.Lib.C32isspace.sourceTU,
  Libunistring.Lib.C32isupper.sourceTU,
  Libunistring.Lib.C32isxdigit.sourceTU,
  Libunistring.Lib.C32tolower.sourceTU,
  Libunistring.Lib.C32width.sourceTU,
  Libunistring.Lib.Float.sourceTU,
  Libunistring.Lib.Fseterr.sourceTU,
  Libunistring.Lib.GetlocalenameLUnsafe.sourceTU,
  Libunistring.Lib.HardLocale.sourceTU,
  Libunistring.Lib.Localcharset.sourceTU,
  Libunistring.Lib.LocalenameEnviron.sourceTU,
  Libunistring.Lib.LocalenameTable.sourceTU,
  Libunistring.Lib.LocalenameUnsafe.sourceTU,
  Libunistring.Lib.Localename.sourceTU,
  Libunistring.Lib.Malloca.sourceTU,
  Libunistring.Lib.Math.sourceTU,
  Libunistring.Lib.Mbchar.sourceTU,
  Libunistring.Lib.MbiterAux.sourceTU,
  Libunistring.Lib.Mbiterf.sourceTU,
  Libunistring.Lib.Mbrtoc32.sourceTU,
  Libunistring.Lib.Mbrtowc.sourceTU,
  Libunistring.Lib.Mbsnlen.sourceTU,
  Libunistring.Lib.Mbszero.sourceTU,
  Libunistring.Lib.Memcmp2.sourceTU,
  Libunistring.Lib.Memeq.sourceTU,
  Libunistring.Lib.PrintfFrexp.sourceTU,
  Libunistring.Lib.PrintfFrexpl.sourceTU,
  Libunistring.Lib.SetlocaleNullUnlocked.sourceTU,
  Libunistring.Lib.SetlocaleNull.sourceTU,
  Libunistring.Lib.StdcRotateLeft.sourceTU,
  Libunistring.Lib.Stdlib.sourceTU,
  Libunistring.Lib.Streq.sourceTU,
  Libunistring.Lib.Striconveh.sourceTU,
  Libunistring.Lib.Striconveha.sourceTU,
  Libunistring.Lib.Strnul.sourceTU,
  Libunistring.Lib.ThreadOptim.sourceTU,
  Libunistring.Lib.Unistd.sourceTU,
  Libunistring.Lib.Version.sourceTU,
  Libunistring.Lib.WctypeH.sourceTU,
  Libunistring.Lib.Xsize.sourceTU
]

end Libunistring.Groups.Lib
