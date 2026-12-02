import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnilbrk.U8WidthLinebreaks

open C99

c_tu_begin sourceTU "lib/unilbrk/u8-width-linebreaks.c"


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
  UC_BREAK_UNDEFINED,
  UC_BREAK_PROHIBITED,
  UC_BREAK_POSSIBLE,
  UC_BREAK_MANDATORY,
  UC_BREAK_HYPHENATION,
  UC_BREAK_CR_BEFORE_LF
};

c_proto extern int u8_width_linebreaks(const uint8_t * s, size_t n, int width, int start_column, int at_end_columns, const char * o, const char * encoding, char * p);

c_proto extern int u8_width_linebreaks_v2(const uint8_t * s, size_t n, int width, int start_column, int at_end_columns, const char * o, const char * encoding, char * p);

c_proto extern void libunistring_u8_possible_linebreaks_loop(const uint8_t * s, size_t n, const char * encoding, int cr, char * p);

c_proto extern int libunistring_u8_width_linebreaks_internal(const uint8_t * s, size_t n, int width, int start_column, int at_end_columns, const char * o, const char * encoding, int cr, char * p);

c_enum {
  LBP_BK = 43,
  LBP_CR = 44,
  LBP_LF = 45,
  LBP_CM = 46,
  LBP_WJ = 0,
  LBP_ZW = 47,
  LBP_GL = 1,
  LBP_SP = 48,
  LBP_B2 = 2,
  LBP_BA = 3,
  LBP_BB = 4,
  LBP_HH = 5,
  LBP_HY = 6,
  LBP_CB = 49,
  LBP_CL = 7,
  LBP_CP1 = 8,
  LBP_CP2 = 9,
  LBP_EX = 10,
  LBP_IN = 11,
  LBP_NS = 12,
  LBP_OP1 = 13,
  LBP_OP2 = 14,
  LBP_QU1 = 15,
  LBP_QU2 = 16,
  LBP_QU3 = 17,
  LBP_IS = 18,
  LBP_NU = 19,
  LBP_PO = 20,
  LBP_PR = 21,
  LBP_SY = 22,
  LBP_AI = 50,
  LBP_AL1 = 23,
  LBP_AL2 = 24,
  LBP_H2 = 25,
  LBP_H3 = 26,
  LBP_HL = 32,
  LBP_ID = 27,
  LBP_EBF = 28,
  LBP_JL = 29,
  LBP_JV = 30,
  LBP_JT = 31,
  LBP_AP = 33,
  LBP_AK = 34,
  LBP_AS = 35,
  LBP_VI = 36,
  LBP_VF = 37,
  LBP_RI = 38,
  LBP_SA1 = 51,
  LBP_SA2 = 39,
  LBP_ZWJ = 40,
  LBP_EB = 41,
  LBP_EM = 42,
  LBP_XX = 52,
  LBP_AKLS_VI = 100,
  LBP_HL_HY = 101
};

c_typedef struct {
  int level1[15];
  int level2[2048];
  unsigned char level3[33792];
} lbrkprop_t;

c_global extern const lbrkprop_t libunistring_unilbrkprop;

c_fn static inline unsigned char unilbrkprop_lookup(ucs4_t uc) {
  unsigned int index1 = uc >> 16;
  if (index1 < 15) {
    int lookup1 = libunistring_unilbrkprop.level1[index1];
    if (lookup1 >= 0) {
      unsigned int index2 = (uc >> 7) & 511;
      int lookup2 = libunistring_unilbrkprop.level2[lookup1 + index2];
      if (lookup2 >= 0) {
        unsigned int index3 = uc & 127;
        return libunistring_unilbrkprop.level3[lookup2 + index3];
      }
    }
  }
  return (((LBP_XX) << 1) | (0));
}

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

c_pp "extern int uc_width(ucs4_t, const char *) __attribute__((pure));"
c_proto extern int uc_width(ucs4_t uc, const char * encoding);

c_fn int libunistring_u8_width_linebreaks_internal(const uint8_t * s, size_t n, int width, int start_column, int at_end_columns, const char * o, const char * encoding, int cr, char * p) {
  libunistring_u8_possible_linebreaks_loop(s, n, encoding, cr, p);
  const uint8_t * s_end = s + n;
  char * last_p = ((void *)0);
  int last_column = start_column;
  int piece_width = 0;
  while (s < s_end) {
    ucs4_t uc;
    int count = u8_mbtouc_unsafe(&uc, s, s_end - s);
    if (o != ((void *)0) && *o != UC_BREAK_UNDEFINED)
      *p = *o;
    if (*p == UC_BREAK_POSSIBLE || *p == UC_BREAK_MANDATORY || *p == UC_BREAK_CR_BEFORE_LF) {
      if (last_p != ((void *)0) && last_column + piece_width > width) {
        *last_p = UC_BREAK_POSSIBLE;
        last_column = 0;
      }
    }
    if (*p == UC_BREAK_MANDATORY || *p == UC_BREAK_CR_BEFORE_LF) {
      last_p = ((void *)0);
      last_column = 0;
      piece_width = 0;
    } else {
      if (*p == UC_BREAK_POSSIBLE) {
        last_p = p;
        last_column += piece_width;
        piece_width = 0;
      }
      *p = UC_BREAK_PROHIBITED;
      int w = uc_width(uc, encoding);
      if (w >= 0)
        piece_width += w;
    }
    s += count;
    p += count;
    if (o != ((void *)0))
      o += count;
  }
  if (last_p != ((void *)0) && last_column + piece_width + at_end_columns > width) {
    *last_p = UC_BREAK_POSSIBLE;
    last_column = 0;
  }
  return last_column + piece_width;
}

c_fn int u8_width_linebreaks(const uint8_t * s, size_t n, int width, int start_column, int at_end_columns, const char * o, const char * encoding, char * p) {
  return libunistring_u8_width_linebreaks_internal(s, n, width, start_column, at_end_columns, o, encoding, -1, p);
}

c_fn int u8_width_linebreaks_v2(const uint8_t * s, size_t n, int width, int start_column, int at_end_columns, const char * o, const char * encoding, char * p) {
  return libunistring_u8_width_linebreaks_internal(s, n, width, start_column, at_end_columns, o, encoding, LBP_CR, p);
}

c_tu_end sourceTU

end Libunistring.LibUnilbrk.U8WidthLinebreaks
