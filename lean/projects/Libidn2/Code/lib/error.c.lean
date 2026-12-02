import C99.DSL
import Libidn2.Contract

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libidn2.Lib.Error

open C99

c_spec_lib C99.Spec
c_spec_pred const_cstr [m', ret] := Libidn2.Spec.ConstCString

c_tu_begin sourceTU "lib/error.c"


c_typedef unsigned long size_t;

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "inline"
c_fn _Bool memeq(const void * __s1, const void * __s2, size_t __n) {
  return !memcmp(__s1, __s2, __n);
}

c_pp "inline"
c_fn _Bool streq(const char * __s1, const char * __s2) {
  return !strcmp(__s1, __s2);
}

c_enum {
  IDN2_OK = 0,
  IDN2_MALLOC = -100,
  IDN2_NO_CODESET = -101,
  IDN2_ICONV_FAIL = -102,
  IDN2_ENCODING_ERROR = -200,
  IDN2_NFC = -201,
  IDN2_PUNYCODE_BAD_INPUT = -202,
  IDN2_PUNYCODE_BIG_OUTPUT = -203,
  IDN2_PUNYCODE_OVERFLOW = -204,
  IDN2_TOO_BIG_DOMAIN = -205,
  IDN2_TOO_BIG_LABEL = -206,
  IDN2_INVALID_ALABEL = -207,
  IDN2_UALABEL_MISMATCH = -208,
  IDN2_INVALID_FLAGS = -209,
  IDN2_NOT_NFC = -300,
  IDN2_2HYPHEN = -301,
  IDN2_HYPHEN_STARTEND = -302,
  IDN2_LEADING_COMBINING = -303,
  IDN2_DISALLOWED = -304,
  IDN2_CONTEXTJ = -305,
  IDN2_CONTEXTJ_NO_RULE = -306,
  IDN2_CONTEXTO = -307,
  IDN2_CONTEXTO_NO_RULE = -308,
  IDN2_UNASSIGNED = -309,
  IDN2_BIDI = -310,
  IDN2_DOT_IN_LABEL = -311,
  IDN2_INVALID_TRANSITIONAL = -312,
  IDN2_INVALID_NONTRANSITIONAL = -313,
  IDN2_ALABEL_ROUNDTRIP_FAILED = -314
};

c_pp "extern const char * idn2_strerror(int) __attribute__((visibility(\"default\"), const));"
c_proto extern const char * idn2_strerror(int rc);

c_pp "extern const char * idn2_strerror_name(int) __attribute__((visibility(\"default\"), const));"
c_proto extern const char * idn2_strerror_name(int rc);

c_fn const char * idn2_strerror(int rc)
  requires true;
  modifies nothing;
  ensures const_cstr();
{
  ;
  switch (rc) {
  case IDN2_OK:
    return "success";
  case IDN2_MALLOC:
    return "out of memory";
  case IDN2_NO_CODESET:
    return "could not determine locale encoding format";
  case IDN2_ICONV_FAIL:
    return "could not convert string to UTF-8";
  case IDN2_ENCODING_ERROR:
    return "string encoding error";
  case IDN2_NFC:
    return "string could not be NFC normalized";
  case IDN2_PUNYCODE_BAD_INPUT:
    return "string contains invalid punycode data";
  case IDN2_PUNYCODE_BIG_OUTPUT:
    return "punycode encoded data will be too large";
  case IDN2_PUNYCODE_OVERFLOW:
    return "punycode conversion resulted in overflow";
  case IDN2_TOO_BIG_DOMAIN:
    return "domain name longer than 255 characters";
  case IDN2_TOO_BIG_LABEL:
    return "domain label longer than 63 characters";
  case IDN2_INVALID_ALABEL:
    return "input A-label is not valid";
  case IDN2_UALABEL_MISMATCH:
    return "input A-label and U-label does not match";
  case IDN2_NOT_NFC:
    return "string is not in Unicode NFC format";
  case IDN2_2HYPHEN:
    return "string contains forbidden two hyphens pattern";
  case IDN2_HYPHEN_STARTEND:
    return "string start/ends with forbidden hyphen";
  case IDN2_LEADING_COMBINING:
    return "string contains a forbidden leading combining character";
  case IDN2_DISALLOWED:
    return "string contains a disallowed character";
  case IDN2_CONTEXTJ:
    return "string contains a forbidden context-j character";
  case IDN2_CONTEXTJ_NO_RULE:
    return "string contains a context-j character with null rule";
  case IDN2_CONTEXTO:
    return "string contains a forbidden context-o character";
  case IDN2_CONTEXTO_NO_RULE:
    return "string contains a context-o character with null rule";
  case IDN2_UNASSIGNED:
    return "string contains unassigned code point";
  case IDN2_BIDI:
    return "string has forbidden bi-directional properties";
  case IDN2_DOT_IN_LABEL:
    return "domain label has forbidden dot (TR46)";
  case IDN2_INVALID_TRANSITIONAL:
    return "domain label has character forbidden in transitional mode (TR46)";
  case IDN2_INVALID_NONTRANSITIONAL:
    return "domain label has character forbidden in non-transitional mode (TR46)";
  case IDN2_ALABEL_ROUNDTRIP_FAILED:
    return "A-label roundtrip failed";
  default:
    return "Unknown error";
  }
}

c_fn const char * idn2_strerror_name(int rc)
  requires true;
  modifies nothing;
  ensures const_cstr();
{
  switch (rc) {
  case IDN2_OK:
    return "IDN2_OK";
  case IDN2_MALLOC:
    return "IDN2_MALLOC";
  case IDN2_NO_CODESET:
    return "IDN2_NO_NODESET";
  case IDN2_ICONV_FAIL:
    return "IDN2_ICONV_FAIL";
  case IDN2_ENCODING_ERROR:
    return "IDN2_ENCODING_ERROR";
  case IDN2_NFC:
    return "IDN2_NFC";
  case IDN2_PUNYCODE_BAD_INPUT:
    return "IDN2_PUNYCODE_BAD_INPUT";
  case IDN2_PUNYCODE_BIG_OUTPUT:
    return "IDN2_PUNYCODE_BIG_OUTPUT";
  case IDN2_PUNYCODE_OVERFLOW:
    return "IDN2_PUNYCODE_OVERFLOW";
  case IDN2_TOO_BIG_DOMAIN:
    return "IDN2_TOO_BIG_DOMAIN";
  case IDN2_TOO_BIG_LABEL:
    return "IDN2_TOO_BIG_LABEL";
  case IDN2_INVALID_ALABEL:
    return "IDN2_INVALID_ALABEL";
  case IDN2_UALABEL_MISMATCH:
    return "IDN2_UALABEL_MISMATCH";
  case IDN2_INVALID_FLAGS:
    return "IDN2_INVALID_FLAGS";
  case IDN2_NOT_NFC:
    return "IDN2_NOT_NFC";
  case IDN2_2HYPHEN:
    return "IDN2_2HYPHEN";
  case IDN2_HYPHEN_STARTEND:
    return "IDN2_HYPHEN_STARTEND";
  case IDN2_LEADING_COMBINING:
    return "IDN2_LEADING_COMBINING";
  case IDN2_DISALLOWED:
    return "IDN2_DISALLOWED";
  case IDN2_CONTEXTJ:
    return "IDN2_CONTEXTJ";
  case IDN2_CONTEXTJ_NO_RULE:
    return "IDN2_CONTEXTJ_NO_RULE";
  case IDN2_CONTEXTO:
    return "IDN2_CONTEXTO";
  case IDN2_CONTEXTO_NO_RULE:
    return "IDN2_CONTEXTO_NO_RULE";
  case IDN2_UNASSIGNED:
    return "IDN2_UNASSIGNED";
  case IDN2_BIDI:
    return "IDN2_BIDI";
  case IDN2_DOT_IN_LABEL:
    return "IDN2_DOT_IN_LABEL";
  case IDN2_INVALID_TRANSITIONAL:
    return "IDN2_INVALID_TRANSITIONAL";
  case IDN2_INVALID_NONTRANSITIONAL:
    return "IDN2_INVALID_NONTRANSITIONAL";
  case IDN2_ALABEL_ROUNDTRIP_FAILED:
    return "IDN2_ALABEL_ROUNDTRIP_FAILED";
  default:
    return "IDN2_UNKNOWN";
  }
}

c_tu_end sourceTU

end Libidn2.Lib.Error
