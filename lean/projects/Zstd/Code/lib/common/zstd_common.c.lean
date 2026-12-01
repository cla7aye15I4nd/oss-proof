import Zstd.Code.lib.«zstd_errors.h»
import Zstd.Contract

/-! zstd version and error queries. See `patches/ZSTD-LICENSE`. -/
namespace Zstd.Common
open C99 Machine

c_spec_lib C99.Spec
c_spec_pred error_flag [] := Zstd.Spec.ErrorFlag
c_spec_pred version_text [m'] := Zstd.Spec.VersionText
c_spec_pred error_code [] := Zstd.Spec.ErrorCode

c_typedef unsigned long size_t;
c_tu_begin commonTU "lib/common/zstd_common.c"
c_include "stddef.h"
c_include_local "../zstd_errors.h"
c_typedef ZSTD_ErrorCode ERR_enum;
c_proto const char *ERR_getErrorString(ERR_enum code);
c_proto unsigned int ZSTD_versionNumber(void);
c_proto const char *ZSTD_versionString(void);
c_proto unsigned int ZSTD_isError(size_t code);
c_proto const char *ZSTD_getErrorName(size_t code);
c_proto ZSTD_ErrorCode ZSTD_getErrorCode(size_t code);
c_proto const char *ZSTD_getErrorString(ZSTD_ErrorCode code);
c_proto int ZSTD_isDeterministicBuild(void);

c_fn static unsigned int ERR_isError(size_t code) {
  return (code > ((size_t)-ZSTD_error_maxCode));
}

c_fn static ERR_enum ERR_getErrorCode(size_t code) {
  if (!ERR_isError(code))
    return (ERR_enum)0;
  return (ERR_enum)(0 - code);
}

c_fn static const char * ERR_getErrorName(size_t code) {
  return ERR_getErrorString(ERR_getErrorCode(code));
}

c_fn unsigned int ZSTD_versionNumber(void)
  requires true;
  ensures ret == 10600;
{
  return (1 * 100 * 100 + 6 * 100 + 0);
}

c_fn const char * ZSTD_versionString(void)
  requires true;
  ensures version_text(ret);
{
  return "1.6.0";
}

c_fn unsigned int ZSTD_isError(size_t code)
  requires true;
  ensures error_flag(code, ret);
{
  return ERR_isError(code);
}

c_fn const char * ZSTD_getErrorName(size_t code)
  requires true;
  ensures cstring(ret);
{
  return ERR_getErrorName(code);
}

c_fn ZSTD_ErrorCode ZSTD_getErrorCode(size_t code)
  requires true;
  ensures error_code(code, ret);
{
  return ERR_getErrorCode(code);
}

c_fn const char * ZSTD_getErrorString(ZSTD_ErrorCode code)
  requires true;
  ensures cstring(ret);
{
  return ERR_getErrorString(code);
}

c_fn int ZSTD_isDeterministicBuild(void)
  requires true;
  ensures ret == 1;
{
  return 1;
}

c_tu_end commonTU

end Zstd.Common
