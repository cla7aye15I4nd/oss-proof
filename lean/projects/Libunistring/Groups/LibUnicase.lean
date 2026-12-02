import Libunistring.Code.lib.unicase.«cased.c»
import Libunistring.Code.lib.unicase.«empty-prefix-context.c»
import Libunistring.Code.lib.unicase.«empty-suffix-context.c»
import Libunistring.Code.lib.unicase.«ignorable.c»
import Libunistring.Code.lib.unicase.«locale-language.c»
import Libunistring.Code.lib.unicase.«special-casing.c»
import Libunistring.Code.lib.unicase.«tocasefold.c»
import Libunistring.Code.lib.unicase.«tolower.c»
import Libunistring.Code.lib.unicase.«totitle.c»
import Libunistring.Code.lib.unicase.«toupper.c»
import Libunistring.Code.lib.unicase.«u16-casecmp.c»
import Libunistring.Code.lib.unicase.«u16-casecoll.c»
import Libunistring.Code.lib.unicase.«u16-casefold.c»
import Libunistring.Code.lib.unicase.«u16-casemap.c»
import Libunistring.Code.lib.unicase.«u16-casexfrm.c»
import Libunistring.Code.lib.unicase.«u16-ct-casefold.c»
import Libunistring.Code.lib.unicase.«u16-ct-tolower.c»
import Libunistring.Code.lib.unicase.«u16-ct-totitle.c»
import Libunistring.Code.lib.unicase.«u16-ct-toupper.c»
import Libunistring.Code.lib.unicase.«u16-is-cased.c»
import Libunistring.Code.lib.unicase.«u16-is-casefolded.c»
import Libunistring.Code.lib.unicase.«u16-is-invariant.c»
import Libunistring.Code.lib.unicase.«u16-is-lowercase.c»
import Libunistring.Code.lib.unicase.«u16-is-titlecase.c»
import Libunistring.Code.lib.unicase.«u16-is-uppercase.c»
import Libunistring.Code.lib.unicase.«u16-prefix-context.c»
import Libunistring.Code.lib.unicase.«u16-suffix-context.c»
import Libunistring.Code.lib.unicase.«u16-tolower.c»
import Libunistring.Code.lib.unicase.«u16-totitle.c»
import Libunistring.Code.lib.unicase.«u16-toupper.c»
import Libunistring.Code.lib.unicase.«u32-casecmp.c»
import Libunistring.Code.lib.unicase.«u32-casecoll.c»
import Libunistring.Code.lib.unicase.«u32-casefold.c»
import Libunistring.Code.lib.unicase.«u32-casemap.c»
import Libunistring.Code.lib.unicase.«u32-casexfrm.c»
import Libunistring.Code.lib.unicase.«u32-ct-casefold.c»
import Libunistring.Code.lib.unicase.«u32-ct-tolower.c»
import Libunistring.Code.lib.unicase.«u32-ct-totitle.c»
import Libunistring.Code.lib.unicase.«u32-ct-toupper.c»
import Libunistring.Code.lib.unicase.«u32-is-cased.c»
import Libunistring.Code.lib.unicase.«u32-is-casefolded.c»
import Libunistring.Code.lib.unicase.«u32-is-invariant.c»
import Libunistring.Code.lib.unicase.«u32-is-lowercase.c»
import Libunistring.Code.lib.unicase.«u32-is-titlecase.c»
import Libunistring.Code.lib.unicase.«u32-is-uppercase.c»
import Libunistring.Code.lib.unicase.«u32-prefix-context.c»
import Libunistring.Code.lib.unicase.«u32-suffix-context.c»
import Libunistring.Code.lib.unicase.«u32-tolower.c»
import Libunistring.Code.lib.unicase.«u32-totitle.c»
import Libunistring.Code.lib.unicase.«u32-toupper.c»
import Libunistring.Code.lib.unicase.«u8-casecmp.c»
import Libunistring.Code.lib.unicase.«u8-casecoll.c»
import Libunistring.Code.lib.unicase.«u8-casefold.c»
import Libunistring.Code.lib.unicase.«u8-casemap.c»
import Libunistring.Code.lib.unicase.«u8-casexfrm.c»
import Libunistring.Code.lib.unicase.«u8-ct-casefold.c»
import Libunistring.Code.lib.unicase.«u8-ct-tolower.c»
import Libunistring.Code.lib.unicase.«u8-ct-totitle.c»
import Libunistring.Code.lib.unicase.«u8-ct-toupper.c»
import Libunistring.Code.lib.unicase.«u8-is-cased.c»
import Libunistring.Code.lib.unicase.«u8-is-casefolded.c»
import Libunistring.Code.lib.unicase.«u8-is-invariant.c»
import Libunistring.Code.lib.unicase.«u8-is-lowercase.c»
import Libunistring.Code.lib.unicase.«u8-is-titlecase.c»
import Libunistring.Code.lib.unicase.«u8-is-uppercase.c»
import Libunistring.Code.lib.unicase.«u8-prefix-context.c»
import Libunistring.Code.lib.unicase.«u8-suffix-context.c»
import Libunistring.Code.lib.unicase.«u8-tolower.c»
import Libunistring.Code.lib.unicase.«u8-totitle.c»
import Libunistring.Code.lib.unicase.«u8-toupper.c»
import Libunistring.Code.lib.unicase.«ulc-casecmp.c»
import Libunistring.Code.lib.unicase.«ulc-casecoll.c»
import Libunistring.Code.lib.unicase.«ulc-casexfrm.c»

namespace Libunistring.Groups.LibUnicase

def files : List C99.TU := [
  Libunistring.LibUnicase.Cased.sourceTU,
  Libunistring.LibUnicase.EmptyPrefixContext.sourceTU,
  Libunistring.LibUnicase.EmptySuffixContext.sourceTU,
  Libunistring.LibUnicase.Ignorable.sourceTU,
  Libunistring.LibUnicase.LocaleLanguage.sourceTU,
  Libunistring.LibUnicase.SpecialCasing.sourceTU,
  Libunistring.LibUnicase.Tocasefold.sourceTU,
  Libunistring.LibUnicase.Tolower.sourceTU,
  Libunistring.LibUnicase.Totitle.sourceTU,
  Libunistring.LibUnicase.Toupper.sourceTU,
  Libunistring.LibUnicase.U16Casecmp.sourceTU,
  Libunistring.LibUnicase.U16Casecoll.sourceTU,
  Libunistring.LibUnicase.U16Casefold.sourceTU,
  Libunistring.LibUnicase.U16Casemap.sourceTU,
  Libunistring.LibUnicase.U16Casexfrm.sourceTU,
  Libunistring.LibUnicase.U16CtCasefold.sourceTU,
  Libunistring.LibUnicase.U16CtTolower.sourceTU,
  Libunistring.LibUnicase.U16CtTotitle.sourceTU,
  Libunistring.LibUnicase.U16CtToupper.sourceTU,
  Libunistring.LibUnicase.U16IsCased.sourceTU,
  Libunistring.LibUnicase.U16IsCasefolded.sourceTU,
  Libunistring.LibUnicase.U16IsInvariant.sourceTU,
  Libunistring.LibUnicase.U16IsLowercase.sourceTU,
  Libunistring.LibUnicase.U16IsTitlecase.sourceTU,
  Libunistring.LibUnicase.U16IsUppercase.sourceTU,
  Libunistring.LibUnicase.U16PrefixContext.sourceTU,
  Libunistring.LibUnicase.U16SuffixContext.sourceTU,
  Libunistring.LibUnicase.U16Tolower.sourceTU,
  Libunistring.LibUnicase.U16Totitle.sourceTU,
  Libunistring.LibUnicase.U16Toupper.sourceTU,
  Libunistring.LibUnicase.U32Casecmp.sourceTU,
  Libunistring.LibUnicase.U32Casecoll.sourceTU,
  Libunistring.LibUnicase.U32Casefold.sourceTU,
  Libunistring.LibUnicase.U32Casemap.sourceTU,
  Libunistring.LibUnicase.U32Casexfrm.sourceTU,
  Libunistring.LibUnicase.U32CtCasefold.sourceTU,
  Libunistring.LibUnicase.U32CtTolower.sourceTU,
  Libunistring.LibUnicase.U32CtTotitle.sourceTU,
  Libunistring.LibUnicase.U32CtToupper.sourceTU,
  Libunistring.LibUnicase.U32IsCased.sourceTU,
  Libunistring.LibUnicase.U32IsCasefolded.sourceTU,
  Libunistring.LibUnicase.U32IsInvariant.sourceTU,
  Libunistring.LibUnicase.U32IsLowercase.sourceTU,
  Libunistring.LibUnicase.U32IsTitlecase.sourceTU,
  Libunistring.LibUnicase.U32IsUppercase.sourceTU,
  Libunistring.LibUnicase.U32PrefixContext.sourceTU,
  Libunistring.LibUnicase.U32SuffixContext.sourceTU,
  Libunistring.LibUnicase.U32Tolower.sourceTU,
  Libunistring.LibUnicase.U32Totitle.sourceTU,
  Libunistring.LibUnicase.U32Toupper.sourceTU,
  Libunistring.LibUnicase.U8Casecmp.sourceTU,
  Libunistring.LibUnicase.U8Casecoll.sourceTU,
  Libunistring.LibUnicase.U8Casefold.sourceTU,
  Libunistring.LibUnicase.U8Casemap.sourceTU,
  Libunistring.LibUnicase.U8Casexfrm.sourceTU,
  Libunistring.LibUnicase.U8CtCasefold.sourceTU,
  Libunistring.LibUnicase.U8CtTolower.sourceTU,
  Libunistring.LibUnicase.U8CtTotitle.sourceTU,
  Libunistring.LibUnicase.U8CtToupper.sourceTU,
  Libunistring.LibUnicase.U8IsCased.sourceTU,
  Libunistring.LibUnicase.U8IsCasefolded.sourceTU,
  Libunistring.LibUnicase.U8IsInvariant.sourceTU,
  Libunistring.LibUnicase.U8IsLowercase.sourceTU,
  Libunistring.LibUnicase.U8IsTitlecase.sourceTU,
  Libunistring.LibUnicase.U8IsUppercase.sourceTU,
  Libunistring.LibUnicase.U8PrefixContext.sourceTU,
  Libunistring.LibUnicase.U8SuffixContext.sourceTU,
  Libunistring.LibUnicase.U8Tolower.sourceTU,
  Libunistring.LibUnicase.U8Totitle.sourceTU,
  Libunistring.LibUnicase.U8Toupper.sourceTU,
  Libunistring.LibUnicase.UlcCasecmp.sourceTU,
  Libunistring.LibUnicase.UlcCasecoll.sourceTU,
  Libunistring.LibUnicase.UlcCasexfrm.sourceTU
]

end Libunistring.Groups.LibUnicase
