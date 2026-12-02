import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnicase.U16SuffixContext

open C99

c_tu_begin sourceTU "lib/unicase/u16-suffix-context.c"


c_typedef long ptrdiff_t;

c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t ucs4_t;

c_struct casing_suffix_context {
  uint32_t first_char_except_ignorable;
  uint32_t bits;
};

c_typedef struct casing_suffix_context casing_suffix_context_t;

c_global extern const casing_suffix_context_t unicase_empty_suffix_context;

c_proto extern casing_suffix_context_t u16_casing_suffix_context(const uint16_t * s, size_t n);

c_proto extern casing_suffix_context_t u16_casing_suffixes_context(const uint16_t * s, size_t n, casing_suffix_context_t a_context);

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

c_proto extern int u8_mbtouc_unsafe_aux(ucs4_t * puc, const uint8_t * s, size_t n);

c_fn static inline int u8_mbtouc_unsafe(ucs4_t * puc, const uint8_t * s, size_t n) {
  uint8_t c = *s;
  if (c < 128) {
    *puc = c;
    return 1;
  } else
    return u8_mbtouc_unsafe_aux(puc, s, n);
}

c_proto extern int u16_mbtouc_unsafe_aux(ucs4_t * puc, const uint16_t * s, size_t n);

c_fn static inline int u16_mbtouc_unsafe(ucs4_t * puc, const uint16_t * s, size_t n) {
  uint16_t c = *s;
  if (c < 55296 || c >= 57344) {
    *puc = c;
    return 1;
  } else
    return u16_mbtouc_unsafe_aux(puc, s, n);
}

c_fn static inline int u32_mbtouc_unsafe(ucs4_t * puc, const uint32_t * s, size_t unnamed_n) {
  uint32_t c = *s;
  if (c < 55296 || (c >= 57344 && c < 1114112))
    *puc = c;
  else
    *puc = 65533;
  return 1;
}

c_proto extern int u8_mbtouc_aux(ucs4_t * puc, const uint8_t * s, size_t n);

c_fn static inline int u8_mbtouc(ucs4_t * puc, const uint8_t * s, size_t n) {
  uint8_t c = *s;
  if (c < 128) {
    *puc = c;
    return 1;
  } else
    return u8_mbtouc_aux(puc, s, n);
}

c_proto extern int u16_mbtouc_aux(ucs4_t * puc, const uint16_t * s, size_t n);

c_fn static inline int u16_mbtouc(ucs4_t * puc, const uint16_t * s, size_t n) {
  uint16_t c = *s;
  if (c < 55296 || c >= 57344) {
    *puc = c;
    return 1;
  } else
    return u16_mbtouc_aux(puc, s, n);
}

c_fn static inline int u32_mbtouc(ucs4_t * puc, const uint32_t * s, size_t unnamed_n) {
  uint32_t c = *s;
  if (c < 55296 || (c >= 57344 && c < 1114112))
    *puc = c;
  else
    *puc = 65533;
  return 1;
}

c_proto extern int u8_uctomb_aux(uint8_t * s, ucs4_t uc, ptrdiff_t n);

c_fn static inline int u8_uctomb(uint8_t * s, ucs4_t uc, ptrdiff_t n) {
  if (uc < 128 && n > 0) {
    s[0] = uc;
    return 1;
  } else
    return u8_uctomb_aux(s, uc, n);
}

c_proto extern int u16_uctomb_aux(uint16_t * s, ucs4_t uc, ptrdiff_t n);

c_fn static inline int u16_uctomb(uint16_t * s, ucs4_t uc, ptrdiff_t n) {
  if (uc < 55296 && n > 0) {
    s[0] = uc;
    return 1;
  } else
    return u16_uctomb_aux(s, uc, n);
}

c_fn static inline int u32_uctomb(uint32_t * s, ucs4_t uc, ptrdiff_t n) {
  if (uc < 55296 || (uc >= 57344 && uc < 1114112)) {
    if (n > 0) {
      *s = uc;
      return 1;
    } else
      return -2;
  } else
    return -1;
}

c_pp "extern _Bool libunistring_uc_is_case_ignorable(ucs4_t) __attribute__((const));"
c_proto extern _Bool libunistring_uc_is_case_ignorable(ucs4_t uc);

c_fn casing_suffix_context_t u16_casing_suffix_context(const uint16_t * s, size_t n) {
  return u16_casing_suffixes_context(s, n, unicase_empty_suffix_context);
}

c_fn casing_suffix_context_t u16_casing_suffixes_context(const uint16_t * s, size_t n, casing_suffix_context_t a_context) {
  casing_suffix_context_t context;
  ucs4_t first_char_except_ignorable = (ucs4_t)(-1);
  int scc_MORE_ABOVE = -1;
  int scc_BEFORE_DOT = -1;
  const uint16_t * s_end = s + n;
  while (s < s_end) {
    ucs4_t uc;
    int count = u16_mbtouc_unsafe(&uc, s, s_end - s);
    if (first_char_except_ignorable == (ucs4_t)(-1)) {
      if (!libunistring_uc_is_case_ignorable(uc))
        first_char_except_ignorable = uc;
    }
    if (scc_MORE_ABOVE < 0) {
      int ccc = uc_combining_class(uc);
      if (ccc == UC_CCC_A)
        scc_MORE_ABOVE = 1;
      else
        if (ccc == UC_CCC_NR)
          scc_MORE_ABOVE = 0;
    }
    if (scc_BEFORE_DOT < 0) {
      if (uc == 775)
        scc_BEFORE_DOT = 2;
      else {
        int ccc = uc_combining_class(uc);
        if (ccc == UC_CCC_A || ccc == UC_CCC_NR)
          scc_BEFORE_DOT = 0;
      }
    }
    if (first_char_except_ignorable != (ucs4_t)(-1) && (scc_MORE_ABOVE | scc_BEFORE_DOT) >= 0)
      break;
    s += count;
  }
  context.first_char_except_ignorable = (first_char_except_ignorable != (ucs4_t)(-1) ? first_char_except_ignorable : a_context.first_char_except_ignorable);
  context.bits = (scc_MORE_ABOVE >= 0 ? scc_MORE_ABOVE : a_context.bits & 1) | (scc_BEFORE_DOT >= 0 ? scc_BEFORE_DOT : a_context.bits & 2);
  return context;
}

c_tu_end sourceTU

end Libunistring.LibUnicase.U16SuffixContext
