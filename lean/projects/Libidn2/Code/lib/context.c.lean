import C99.DSL
import Libidn2.Contract

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libidn2.Lib.Context

open C99

c_spec_lib C99.Spec
c_spec_pred bool_val [ret] := Libidn2.Spec.BoolVal

c_tu_begin sourceTU "lib/context.c"


c_typedef unsigned int __uint32_t;

c_typedef __uint32_t uint32_t;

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

c_pp "int _idn2_contextj_p(uint32_t) __attribute__((const));"
c_proto int _idn2_contextj_p(uint32_t cp);

c_pp "int _idn2_contexto_p(uint32_t) __attribute__((const));"
c_proto int _idn2_contexto_p(uint32_t cp);

c_typedef uint32_t ucs4_t;

c_enum {
  UC_CCC_NR = 0,
  UC_CCC_OV = 1,
  UC_CCC_NK = 7,
  UC_CCC_KV = 8,
  UC_CCC_VR = 9,
  UC_CCC_ATBL = 200,
  UC_CCC_ATB = 202,
  UC_CCC_ATA = 214,
  UC_CCC_ATAR = 216,
  UC_CCC_BL = 218,
  UC_CCC_B = 220,
  UC_CCC_BR = 222,
  UC_CCC_L = 224,
  UC_CCC_R = 226,
  UC_CCC_AL = 228,
  UC_CCC_A = 230,
  UC_CCC_AR = 232,
  UC_CCC_DB = 233,
  UC_CCC_DA = 234,
  UC_CCC_IS = 240
};

c_pp "extern int uc_combining_class(ucs4_t) __attribute__((const));"
c_proto extern int uc_combining_class(ucs4_t uc);

c_enum {
  UC_JOINING_TYPE_U,
  UC_JOINING_TYPE_T,
  UC_JOINING_TYPE_C,
  UC_JOINING_TYPE_L,
  UC_JOINING_TYPE_R,
  UC_JOINING_TYPE_D
};

c_pp "extern int uc_joining_type(ucs4_t) __attribute__((const));"
c_proto extern int uc_joining_type(ucs4_t uc);

c_typedef struct {
  unsigned int code : 21;
  unsigned int start : 1;
  unsigned int end : 1;
} uc_interval_t;

c_typedef struct {
  unsigned int nintervals;
  const uc_interval_t * intervals;
  const char * name;
} uc_script_t;

c_pp "extern const uc_script_t * uc_script(ucs4_t) __attribute__((const));"
c_proto extern const uc_script_t * uc_script(ucs4_t uc);

c_pp "int _idn2_contextj_rule(const uint32_t *, size_t, size_t) __attribute__((pure));"
c_proto int _idn2_contextj_rule(const uint32_t * label, size_t llen, size_t pos);

c_pp "int _idn2_contexto_rule(const uint32_t *, size_t, size_t) __attribute__((pure));"
c_proto int _idn2_contexto_rule(const uint32_t * label, size_t llen, size_t pos);

c_pp "_Bool _idn2_contexto_with_rule(uint32_t) __attribute__((const));"
c_proto _Bool _idn2_contexto_with_rule(uint32_t cp);

c_fn int _idn2_contextj_rule(const uint32_t * label, size_t llen, size_t pos) {
  uint32_t cp;
  if (llen == 0)
    return IDN2_OK;
  cp = label[pos];
  if (!_idn2_contextj_p(cp))
    return IDN2_OK;
  switch (cp) {
  case 8204:
    if (pos > 0) {
      uint32_t before_cp = label[pos - 1];
      int cc = uc_combining_class(before_cp);
      if (cc == UC_CCC_VR)
        return IDN2_OK;
    }
  if (pos == 0 || pos == llen - 1)
    return IDN2_CONTEXTJ;
  {
    int jt;
    size_t tmp;
    for (tmp = pos - 1; ; tmp.-) {
      jt = uc_joining_type(label[tmp]);
      if (jt == UC_JOINING_TYPE_L || jt == UC_JOINING_TYPE_D)
        break;
      if (tmp == 0)
        return IDN2_CONTEXTJ;
      if (jt == UC_JOINING_TYPE_T)
        continue;
      return IDN2_CONTEXTJ;
    }
    for (tmp = pos + 1; tmp < llen; tmp++) {
      jt = uc_joining_type(label[tmp]);
      if (jt == UC_JOINING_TYPE_R || jt == UC_JOINING_TYPE_D)
        break;
      if (tmp == llen - 1)
        return IDN2_CONTEXTJ;
      if (jt == UC_JOINING_TYPE_T)
        continue;
      return IDN2_CONTEXTJ;
    }
  }
  return IDN2_OK;
  break;
  case 8205:
    if (pos > 0) {
      uint32_t before_cp = label[pos - 1];
      int cc = uc_combining_class(before_cp);
      if (cc == UC_CCC_VR)
        return IDN2_OK;
    }
  return IDN2_CONTEXTJ;
  }
  return IDN2_CONTEXTJ_NO_RULE;
}

c_fn static const char * _uc_script_name(ucs4_t uc) {
  const uc_script_t * ucs = uc_script(uc);
  if (!ucs)
    return "";
  return ucs->name;
}

c_fn int _idn2_contexto_rule(const uint32_t * label, size_t llen, size_t pos) {
  uint32_t cp = label[pos];
  if (!_idn2_contexto_p(cp))
    return IDN2_OK;
  switch (cp) {
  case 183:
    if (llen < 3)
      return IDN2_CONTEXTO;
  if (pos == 0 || pos == llen - 1)
    return IDN2_CONTEXTO;
  if (label[pos - 1] == 108 && label[pos + 1] == 108)
    return IDN2_OK;
  return IDN2_CONTEXTO;
  break;
  case 885:
    if (pos == llen - 1)
      return IDN2_CONTEXTO;
  if (strcmp(_uc_script_name(label[pos + 1]), "Greek") == 0)
    return IDN2_OK;
  return IDN2_CONTEXTO;
  break;
  case 1523:
  case 1524:
    if (pos == 0)
      return IDN2_CONTEXTO;
  if (strcmp(_uc_script_name(label[pos - 1]), "Hebrew") == 0)
    return IDN2_OK;
  return IDN2_CONTEXTO;
  break;
  case 1632:
  case 1633:
  case 1634:
  case 1635:
  case 1636:
  case 1637:
  case 1638:
  case 1639:
  case 1640:
  case 1641:
    {
      size_t i;
      for (i = 0; i < llen; i++)
        if (label[i] >= 1776 && label[i] <= 1785)
          return IDN2_CONTEXTO;
      return IDN2_OK;
      break;
    }
  case 1776:
  case 1777:
  case 1778:
  case 1779:
  case 1780:
  case 1781:
  case 1782:
  case 1783:
  case 1784:
  case 1785:
    {
      size_t i;
      for (i = 0; i < llen; i++)
        if (label[i] >= 1632 && label[i] <= 1641)
          return IDN2_CONTEXTO;
      return IDN2_OK;
      break;
    }
  case 12539:
    {
      size_t i;
      _Bool script_ok = 0;
      for (i = 0; !script_ok && i < llen; i++)
        if (strcmp(_uc_script_name(label[i]), "Hiragana") == 0 || strcmp(_uc_script_name(label[i]), "Katakana") == 0 || strcmp(_uc_script_name(label[i]), "Han") == 0)
          script_ok = 1;
      if (script_ok)
        return IDN2_OK;
      return IDN2_CONTEXTO;
      break;
    }
  }
  return IDN2_CONTEXTO_NO_RULE;
}

c_fn _Bool _idn2_contexto_with_rule(uint32_t cp)
  requires true;
  modifies nothing;
  ensures bool_val(lean(decide (cp.toNat = 183 ∨ cp.toNat = 885 ∨ cp.toNat = 1523 ∨ cp.toNat = 1524 ∨ (1632 ≤ cp.toNat ∧ cp.toNat ≤ 1641) ∨ (1776 ≤ cp.toNat ∧ cp.toNat ≤ 1785) ∨ cp.toNat = 12539)));
{
  switch (cp) {
  case 183:
  case 885:
  case 1523:
  case 1524:
  case 1632:
  case 1633:
  case 1634:
  case 1635:
  case 1636:
  case 1637:
  case 1638:
  case 1639:
  case 1640:
  case 1641:
  case 1776:
  case 1777:
  case 1778:
  case 1779:
  case 1780:
  case 1781:
  case 1782:
  case 1783:
  case 1784:
  case 1785:
  case 12539:
    return 1;
  break;
  }
  return 0;
}

c_tu_end sourceTU

end Libidn2.Lib.Context
