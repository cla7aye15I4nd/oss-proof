import Libunistring.Code.lib.uninorm.«canonical-decomposition.c»
import Libunistring.Code.lib.uninorm.«compat-decomposition.c»
import Libunistring.Code.lib.uninorm.«composition.c»
import Libunistring.Code.lib.uninorm.«decompose-internal.c»
import Libunistring.Code.lib.uninorm.«decomposing-form.c»
import Libunistring.Code.lib.uninorm.«decomposition-table.c»
import Libunistring.Code.lib.uninorm.«decomposition.c»
import Libunistring.Code.lib.uninorm.«nfc.c»
import Libunistring.Code.lib.uninorm.«nfd.c»
import Libunistring.Code.lib.uninorm.«nfkc.c»
import Libunistring.Code.lib.uninorm.«nfkd.c»
import Libunistring.Code.lib.uninorm.«u16-normalize.c»
import Libunistring.Code.lib.uninorm.«u16-normcmp.c»
import Libunistring.Code.lib.uninorm.«u16-normcoll.c»
import Libunistring.Code.lib.uninorm.«u16-normxfrm.c»
import Libunistring.Code.lib.uninorm.«u32-normalize.c»
import Libunistring.Code.lib.uninorm.«u32-normcmp.c»
import Libunistring.Code.lib.uninorm.«u32-normcoll.c»
import Libunistring.Code.lib.uninorm.«u32-normxfrm.c»
import Libunistring.Code.lib.uninorm.«u8-normalize.c»
import Libunistring.Code.lib.uninorm.«u8-normcmp.c»
import Libunistring.Code.lib.uninorm.«u8-normcoll.c»
import Libunistring.Code.lib.uninorm.«u8-normxfrm.c»
import Libunistring.Code.lib.uninorm.«uninorm-filter.c»

namespace Libunistring.Groups.LibUninorm

def files : List C99.TU := [
  Libunistring.LibUninorm.CanonicalDecomposition.sourceTU,
  Libunistring.LibUninorm.CompatDecomposition.sourceTU,
  Libunistring.LibUninorm.Composition.sourceTU,
  Libunistring.LibUninorm.DecomposeInternal.sourceTU,
  Libunistring.LibUninorm.DecomposingForm.sourceTU,
  Libunistring.LibUninorm.DecompositionTable.sourceTU,
  Libunistring.LibUninorm.Decomposition.sourceTU,
  Libunistring.LibUninorm.Nfc.sourceTU,
  Libunistring.LibUninorm.Nfd.sourceTU,
  Libunistring.LibUninorm.Nfkc.sourceTU,
  Libunistring.LibUninorm.Nfkd.sourceTU,
  Libunistring.LibUninorm.U16Normalize.sourceTU,
  Libunistring.LibUninorm.U16Normcmp.sourceTU,
  Libunistring.LibUninorm.U16Normcoll.sourceTU,
  Libunistring.LibUninorm.U16Normxfrm.sourceTU,
  Libunistring.LibUninorm.U32Normalize.sourceTU,
  Libunistring.LibUninorm.U32Normcmp.sourceTU,
  Libunistring.LibUninorm.U32Normcoll.sourceTU,
  Libunistring.LibUninorm.U32Normxfrm.sourceTU,
  Libunistring.LibUninorm.U8Normalize.sourceTU,
  Libunistring.LibUninorm.U8Normcmp.sourceTU,
  Libunistring.LibUninorm.U8Normcoll.sourceTU,
  Libunistring.LibUninorm.U8Normxfrm.sourceTU,
  Libunistring.LibUninorm.UninormFilter.sourceTU
]

end Libunistring.Groups.LibUninorm
