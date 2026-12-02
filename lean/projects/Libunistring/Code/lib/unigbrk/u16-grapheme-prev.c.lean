import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnigbrk.U16GraphemePrev

open C99

c_tu_begin sourceTU "lib/unigbrk/u16-grapheme-prev.c"


c_typedef long ptrdiff_t;

c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t ucs4_t;

c_enum {
  GBP_OTHER = 0,
  GBP_CR = 1,
  GBP_LF = 2,
  GBP_CONTROL = 3,
  GBP_EXTEND = 4,
  GBP_PREPEND = 5,
  GBP_SPACINGMARK = 6,
  GBP_L = 7,
  GBP_V = 8,
  GBP_T = 9,
  GBP_LV = 10,
  GBP_LVT = 11,
  GBP_RI = 12,
  GBP_ZWJ = 13,
  GBP_EB = 14,
  GBP_EM = 15,
  GBP_GAZ = 16,
  GBP_EBG = 17
};

c_pp "extern int uc_graphemeclusterbreak_property(ucs4_t) __attribute__((const));"
c_proto extern int uc_graphemeclusterbreak_property(ucs4_t uc);

c_pp "extern const uint16_t * u16_grapheme_prev(const uint16_t *, const uint16_t *) __attribute__((pure));"
c_proto extern const uint16_t * u16_grapheme_prev(const uint16_t * s, const uint16_t * start);

c_pp "extern _Bool uc_is_property_extended_pictographic(ucs4_t) __attribute__((const));"
c_proto extern _Bool uc_is_property_extended_pictographic(ucs4_t uc);

c_enum { UC_INDIC_CONJUNCT_BREAK_NONE, UC_INDIC_CONJUNCT_BREAK_CONSONANT, UC_INDIC_CONJUNCT_BREAK_LINKER, UC_INDIC_CONJUNCT_BREAK_EXTEND };

c_pp "extern int uc_indic_conjunct_break(ucs4_t) __attribute__((const));"
c_proto extern int uc_indic_conjunct_break(ucs4_t uc);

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

c_proto extern const uint16_t * u16_prev(ucs4_t * puc, const uint16_t * s, const uint16_t * start);

c_fn static _Bool ends_with_incb_linker_extended(const uint16_t * s, const uint16_t * s_start) {
  while (s > s_start) {
    ucs4_t uc;
    const uint16_t * prev_s = u16_prev(&uc, s, s_start);
    if (prev_s == ((void *)0))
      break;
    int incb = uc_indic_conjunct_break(uc);
    if (incb == UC_INDIC_CONJUNCT_BREAK_LINKER)
      return 1;
    if (incb != UC_INDIC_CONJUNCT_BREAK_EXTEND)
      break;
    s = prev_s;
  }
  return 0;
}

c_fn static _Bool ends_with_emoji_modifier_sequence(const uint16_t * s, const uint16_t * s_start) {
  while (s > s_start) {
    ucs4_t uc;
    const uint16_t * prev_s = u16_prev(&uc, s, s_start);
    if (prev_s == ((void *)0))
      break;
    if (uc_is_property_extended_pictographic(uc))
      return 1;
    if (uc_graphemeclusterbreak_property(uc) != GBP_EXTEND)
      break;
    s = prev_s;
  }
  return 0;
}

c_fn static size_t ends_with_ri_count(const uint16_t * s, const uint16_t * s_start) {
  size_t ri_count = 0;
  while (s > s_start) {
    ucs4_t uc;
    const uint16_t * prev_s = u16_prev(&uc, s, s_start);
    if (prev_s == ((void *)0))
      break;
    if (uc_graphemeclusterbreak_property(uc) == GBP_RI)
      ri_count++;
    else
      break;
    s = prev_s;
  }
  return ri_count;
}

c_fn const uint16_t * u16_grapheme_prev(const uint16_t * s, const uint16_t * s_start) {
  if (s == s_start)
    return ((void *)0);
  int next_char_prop = -1;
  int next_char_incb = -1;
  _Bool next_char_epic = 0;
  do {
    ucs4_t uc;
    const uint16_t * prev_s = u16_prev(&uc, s, s_start);
    if (prev_s == ((void *)0)) {
      return s_start;
    }
    int prop = uc_graphemeclusterbreak_property(uc);
    int incb = uc_indic_conjunct_break(uc);
    _Bool epic = uc_is_property_extended_pictographic(uc);
    if (next_char_prop < 0)
      ;
    else {
      if (prop == GBP_CR && next_char_prop == GBP_LF)
        ;
      else
        if ((prop == GBP_CR || prop == GBP_LF || prop == GBP_CONTROL) || (next_char_prop == GBP_CR || next_char_prop == GBP_LF || next_char_prop == GBP_CONTROL))
          break;
        else
          if ((prop == GBP_L && (next_char_prop == GBP_L || next_char_prop == GBP_V || next_char_prop == GBP_LV || next_char_prop == GBP_LVT)) || ((prop == GBP_LV || prop == GBP_V) && (next_char_prop == GBP_V || next_char_prop == GBP_T)) || ((prop == GBP_LVT || prop == GBP_T) && next_char_prop == GBP_T))
            ;
          else
            if (next_char_prop == GBP_EXTEND || next_char_prop == GBP_ZWJ)
              ;
            else
              if (next_char_prop == GBP_SPACINGMARK)
                ;
              else
                if (prop == GBP_PREPEND)
                  ;
                else
                  if (next_char_incb == UC_INDIC_CONJUNCT_BREAK_CONSONANT && ends_with_incb_linker_extended(s, s_start))
                    ;
                  else
                    if (next_char_epic && prop == GBP_ZWJ && ends_with_emoji_modifier_sequence(prev_s, s_start))
                      ;
                    else
                      if (next_char_prop == GBP_RI && prop == GBP_RI && (ends_with_ri_count(prev_s, s_start) % 2) == 0)
                        ;
                      else
                        break;
    }
    s = prev_s;
    next_char_prop = prop;
    next_char_incb = incb;
    next_char_epic = epic;
  } while (s > s_start);
  return s;
}

c_tu_end sourceTU

end Libunistring.LibUnigbrk.U16GraphemePrev
