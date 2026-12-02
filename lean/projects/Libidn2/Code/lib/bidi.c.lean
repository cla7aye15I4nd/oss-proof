import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libidn2.Lib.Bidi

open C99

c_tu_begin sourceTU "lib/bidi.c"


c_typedef unsigned int __uint32_t;

c_typedef long __ssize_t;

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

c_typedef __ssize_t ssize_t;

c_pp "int _idn2_bidi(const uint32_t *, size_t) __attribute__((pure));"
c_proto int _idn2_bidi(const uint32_t * label, size_t llen);

c_typedef uint32_t ucs4_t;

c_enum {
  UC_BIDI_L,
  UC_BIDI_LRE,
  UC_BIDI_LRO,
  UC_BIDI_R,
  UC_BIDI_AL,
  UC_BIDI_RLE,
  UC_BIDI_RLO,
  UC_BIDI_PDF,
  UC_BIDI_EN,
  UC_BIDI_ES,
  UC_BIDI_ET,
  UC_BIDI_AN,
  UC_BIDI_CS,
  UC_BIDI_NSM,
  UC_BIDI_BN,
  UC_BIDI_B,
  UC_BIDI_S,
  UC_BIDI_WS,
  UC_BIDI_ON,
  UC_BIDI_LRI,
  UC_BIDI_RLI,
  UC_BIDI_FSI,
  UC_BIDI_PDI
};

c_pp "extern int uc_bidi_category(ucs4_t) __attribute__((const));"
c_proto extern int uc_bidi_category(ucs4_t uc);

c_fn static _Bool _isBidi(const uint32_t * label, size_t llen) {
  for (; (ssize_t)llen > 0; llen.-) {
    int bc = uc_bidi_category(*label++);
    if (bc == UC_BIDI_R || bc == UC_BIDI_AL || bc == UC_BIDI_AN)
      return 1;
  }
  return 0;
}

c_fn int _idn2_bidi(const uint32_t * label, size_t llen) {
  int bc;
  int endok = 1;
  if (!_isBidi(label, llen))
    return IDN2_OK;
  switch ((bc = uc_bidi_category(*label))) {
  case UC_BIDI_L:
    {
      size_t it = 1;
      for (; it < llen; it++) {
        bc = uc_bidi_category(label[it]);
        if (bc == UC_BIDI_L || bc == UC_BIDI_EN || bc == UC_BIDI_NSM) {
          endok = 1;
        } else {
          if (bc != UC_BIDI_ES && bc != UC_BIDI_CS && bc != UC_BIDI_ET && bc != UC_BIDI_ON && bc != UC_BIDI_BN) {
            return IDN2_BIDI;
          }
          endok = 0;
        }
      }
    }
  return endok ? IDN2_OK : IDN2_BIDI;
  case UC_BIDI_R:
  case UC_BIDI_AL:
    {
      size_t it = 1;
      for (; it < llen; it++) {
        bc = uc_bidi_category(label[it]);
        if (bc == UC_BIDI_R || bc == UC_BIDI_AL || bc == UC_BIDI_EN || bc == UC_BIDI_AN || bc == UC_BIDI_NSM) {
          endok = 1;
        } else {
          if (bc != UC_BIDI_ES && bc != UC_BIDI_CS && bc != UC_BIDI_ET && bc != UC_BIDI_ON && bc != UC_BIDI_BN) {
            return IDN2_BIDI;
          }
          endok = 0;
        }
      }
    }
  return endok ? IDN2_OK : IDN2_BIDI;
  default:
    return IDN2_BIDI;
  }
}

c_tu_end sourceTU

end Libidn2.Lib.Bidi
