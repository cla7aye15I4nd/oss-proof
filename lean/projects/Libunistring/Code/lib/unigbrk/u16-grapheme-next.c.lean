import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnigbrk.U16GraphemeNext

open C99

c_tu_begin sourceTU "lib/unigbrk/u16-grapheme-next.c"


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

c_pp "extern const uint16_t * u16_grapheme_next(const uint16_t *, const uint16_t *) __attribute__((pure));"
c_proto extern const uint16_t * u16_grapheme_next(const uint16_t * s, const uint16_t * end);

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

c_fn const uint16_t * u16_grapheme_next(const uint16_t * s, const uint16_t * s_end) {
  if (s == s_end)
    return ((void *)0);
  int last_char_prop = -1;
  _Bool incb_linker_extended = 0;
  _Bool emoji_modifier_sequence = 0;
  _Bool emoji_modifier_sequence_before_last_char = 0;
  size_t ri_count = 0;
  do {
    ucs4_t uc;
    int count = u16_mbtouc(&uc, s, s_end - s);
    int prop = uc_graphemeclusterbreak_property(uc);
    int incb = uc_indic_conjunct_break(uc);
    if (last_char_prop < 0)
      ;
    else {
      if (last_char_prop == GBP_CR && prop == GBP_LF)
        ;
      else
        if ((last_char_prop == GBP_CR || last_char_prop == GBP_LF || last_char_prop == GBP_CONTROL) || (prop == GBP_CR || prop == GBP_LF || prop == GBP_CONTROL))
          break;
        else
          if ((last_char_prop == GBP_L && (prop == GBP_L || prop == GBP_V || prop == GBP_LV || prop == GBP_LVT)) || ((last_char_prop == GBP_LV || last_char_prop == GBP_V) && (prop == GBP_V || prop == GBP_T)) || ((last_char_prop == GBP_LVT || last_char_prop == GBP_T) && prop == GBP_T))
            ;
          else
            if (prop == GBP_EXTEND || prop == GBP_ZWJ)
              ;
            else
              if (prop == GBP_SPACINGMARK)
                ;
              else
                if (last_char_prop == GBP_PREPEND)
                  ;
                else
                  if (incb_linker_extended && incb == UC_INDIC_CONJUNCT_BREAK_CONSONANT)
                    ;
                  else
                    if (last_char_prop == GBP_ZWJ && emoji_modifier_sequence_before_last_char && uc_is_property_extended_pictographic(uc))
                      ;
                    else
                      if (prop == GBP_RI && (ri_count % 2) != 0)
                        ;
                      else
                        break;
    }
    incb_linker_extended = (incb == UC_INDIC_CONJUNCT_BREAK_LINKER || (incb_linker_extended && incb == UC_INDIC_CONJUNCT_BREAK_EXTEND));
    emoji_modifier_sequence_before_last_char = emoji_modifier_sequence;
    emoji_modifier_sequence = (emoji_modifier_sequence && prop == GBP_EXTEND) || uc_is_property_extended_pictographic(uc);
    last_char_prop = prop;
    if (prop == GBP_RI)
      ri_count++;
    else
      ri_count = 0;
    s += count;
  } while (s < s_end);
  return s;
}

c_tu_end sourceTU

end Libunistring.LibUnigbrk.U16GraphemeNext
