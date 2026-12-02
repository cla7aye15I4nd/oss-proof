import Libidn2.Code.lib.«free.c»

import Libidn2.Code.gl.«basename-lgpl.c»
import Libidn2.Code.gl.«c-ctype.c»
import Libidn2.Code.gl.«c-strcasecmp.c»
import Libidn2.Code.gl.«c-strncasecmp.c»
import Libidn2.Code.gl.«cloexec.c»
import Libidn2.Code.gl.«fcntl.c»
import Libidn2.Code.gl.«fd-hook.c»
import Libidn2.Code.gl.«fseterr.c»
import Libidn2.Code.gl.«getdelim.c»
import Libidn2.Code.gl.«getline.c»
import Libidn2.Code.gl.«getprogname.c»
import Libidn2.Code.gl.«localcharset.c»
import Libidn2.Code.gl.«malloca.c»
import Libidn2.Code.gl.«progname.c»
import Libidn2.Code.gl.«stat-time.c»
import Libidn2.Code.gl.«stdlib.c»
import Libidn2.Code.gl.«striconveh.c»
import Libidn2.Code.gl.«striconveha.c»
import Libidn2.Code.gl.«string.c»
import Libidn2.Code.gl.uniconv.«u8-conv-from-enc.c»
import Libidn2.Code.gl.uniconv.«u8-strconv-from-enc.c»
import Libidn2.Code.gl.uniconv.«u8-strconv-from-locale.c»
import Libidn2.Code.gl.uniconv.«u8-strconv-to-enc.c»
import Libidn2.Code.gl.uniconv.«u8-strconv-to-locale.c»
import Libidn2.Code.gl.unictype.«bidi_of.c»
import Libidn2.Code.gl.unictype.«categ_M.c»
import Libidn2.Code.gl.unictype.«categ_none.c»
import Libidn2.Code.gl.unictype.«categ_of.c»
import Libidn2.Code.gl.unictype.«categ_test.c»
import Libidn2.Code.gl.unictype.«combiningclass.c»
import Libidn2.Code.gl.unictype.«joiningtype_of.c»
import Libidn2.Code.gl.unictype.«scripts.c»
import Libidn2.Code.gl.uninorm.«canonical-decomposition.c»
import Libidn2.Code.gl.uninorm.«composition.c»
import Libidn2.Code.gl.uninorm.«decompose-internal.c»
import Libidn2.Code.gl.uninorm.«decomposition-table.c»
import Libidn2.Code.gl.uninorm.«nfc.c»
import Libidn2.Code.gl.uninorm.«nfd.c»
import Libidn2.Code.gl.uninorm.«u32-normalize.c»
import Libidn2.Code.gl.«unistd.c»
import Libidn2.Code.gl.unistr.«u32-cmp.c»
import Libidn2.Code.gl.unistr.«u32-cpy-alloc.c»
import Libidn2.Code.gl.unistr.«u32-cpy.c»
import Libidn2.Code.gl.unistr.«u32-mbtouc-unsafe.c»
import Libidn2.Code.gl.unistr.«u32-strlen.c»
import Libidn2.Code.gl.unistr.«u32-to-u8.c»
import Libidn2.Code.gl.unistr.«u32-uctomb.c»
import Libidn2.Code.gl.unistr.«u8-check.c»
import Libidn2.Code.gl.unistr.«u8-mblen.c»
import Libidn2.Code.gl.unistr.«u8-mbtouc-aux.c»
import Libidn2.Code.gl.unistr.«u8-mbtouc-unsafe-aux.c»
import Libidn2.Code.gl.unistr.«u8-mbtouc-unsafe.c»
import Libidn2.Code.gl.unistr.«u8-mbtouc.c»
import Libidn2.Code.gl.unistr.«u8-mbtoucr.c»
import Libidn2.Code.gl.unistr.«u8-prev.c»
import Libidn2.Code.gl.unistr.«u8-strlen.c»
import Libidn2.Code.gl.unistr.«u8-to-u32.c»
import Libidn2.Code.gl.unistr.«u8-uctomb-aux.c»
import Libidn2.Code.gl.unistr.«u8-uctomb.c»
import Libidn2.Code.gl.«version-etc.c»
import Libidn2.Code.lib.«bidi.c»
import Libidn2.Code.lib.«context.c»
import Libidn2.Code.lib.«data.c»
import Libidn2.Code.lib.«decode.c»
import Libidn2.Code.lib.«error.c»
import Libidn2.Code.lib.«idna.c»
import Libidn2.Code.lib.«lookup.c»
import Libidn2.Code.lib.«punycode.c»
import Libidn2.Code.lib.«register.c»
import Libidn2.Code.lib.«tables.c»
import Libidn2.Code.lib.«tr46map.c»
import Libidn2.Code.lib.«version.c»

namespace Libidn2

def contractedFiles : List C99.TU :=
  [Free.freeTU,
   Gl.CCtype.sourceTU,
   Gl.String.sourceTU,
   Lib.Error.sourceTU,
   Lib.Context.sourceTU,
   Gl.StatTime.sourceTU,
   Gl.Fseterr.sourceTU,
   GlUnistr.U8Strlen.sourceTU,
   GlUnistr.U32Cpy.sourceTU,
   GlUnistr.U8Mblen.sourceTU]

def allFiles : List C99.TU := contractedFiles ++
  [
   Gl.BasenameLgpl.sourceTU,
   Gl.CStrcasecmp.sourceTU,
   Gl.CStrncasecmp.sourceTU,
   Gl.Cloexec.sourceTU,
   Gl.Fcntl.sourceTU,
   Gl.FdHook.sourceTU,
   Gl.Getdelim.sourceTU,
   Gl.Getline.sourceTU,
   Gl.Getprogname.sourceTU,
   Gl.Localcharset.sourceTU,
   Gl.Malloca.sourceTU,
   Gl.Progname.sourceTU,
   Gl.Stdlib.sourceTU,
   Gl.Striconveh.sourceTU,
   Gl.Striconveha.sourceTU,
   GlUniconv.U8ConvFromEnc.sourceTU,
   GlUniconv.U8StrconvFromEnc.sourceTU,
   GlUniconv.U8StrconvFromLocale.sourceTU,
   GlUniconv.U8StrconvToEnc.sourceTU,
   GlUniconv.U8StrconvToLocale.sourceTU,
   GlUnictype.BidiOf.sourceTU,
   GlUnictype.CategM.sourceTU,
   GlUnictype.CategNone.sourceTU,
   GlUnictype.CategOf.sourceTU,
   GlUnictype.CategTest.sourceTU,
   GlUnictype.Combiningclass.sourceTU,
   GlUnictype.JoiningtypeOf.sourceTU,
   GlUnictype.Scripts.sourceTU,
   GlUninorm.CanonicalDecomposition.sourceTU,
   GlUninorm.Composition.sourceTU,
   GlUninorm.DecomposeInternal.sourceTU,
   GlUninorm.DecompositionTable.sourceTU,
   GlUninorm.Nfc.sourceTU,
   GlUninorm.Nfd.sourceTU,
   GlUninorm.U32Normalize.sourceTU,
   Gl.Unistd.sourceTU,
   GlUnistr.U32Cmp.sourceTU,
   GlUnistr.U32CpyAlloc.sourceTU,
   GlUnistr.U32MbtoucUnsafe.sourceTU,
   GlUnistr.U32Strlen.sourceTU,
   GlUnistr.U32ToU8.sourceTU,
   GlUnistr.U32Uctomb.sourceTU,
   GlUnistr.U8Check.sourceTU,
   GlUnistr.U8MbtoucAux.sourceTU,
   GlUnistr.U8MbtoucUnsafeAux.sourceTU,
   GlUnistr.U8MbtoucUnsafe.sourceTU,
   GlUnistr.U8Mbtouc.sourceTU,
   GlUnistr.U8Mbtoucr.sourceTU,
   GlUnistr.U8Prev.sourceTU,
   GlUnistr.U8ToU32.sourceTU,
   GlUnistr.U8UctombAux.sourceTU,
   GlUnistr.U8Uctomb.sourceTU,
   Gl.VersionEtc.sourceTU,
   Lib.Bidi.sourceTU,
   Lib.Data.sourceTU,
   Lib.Decode.sourceTU,
   Lib.Idna.sourceTU,
   Lib.Lookup.sourceTU,
   Lib.Punycode.sourceTU,
   Lib.Register.sourceTU,
   Lib.Tables.sourceTU,
   Lib.Tr46map.sourceTU,
   Lib.Version.sourceTU]

def allContracts : List (C99.FnContract Unit) :=
  Free.freeTUContracts ++
  Gl.CCtype.sourceTUContracts ++
  Lib.Error.sourceTUContracts ++
  Lib.Context.sourceTUContracts ++
  Gl.String.sourceTUContracts ++
  Gl.StatTime.sourceTUContracts ++
  Gl.Fseterr.sourceTUContracts ++
  GlUnistr.U8Strlen.sourceTUContracts ++
  GlUnistr.U32Cpy.sourceTUContracts ++
  GlUnistr.U8Mblen.sourceTUContracts

end Libidn2
