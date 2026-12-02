import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnilbrk.U16PossibleLinebreaks

open C99

c_tu_begin sourceTU "lib/unilbrk/u16-possible-linebreaks.c"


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

c_proto extern void u16_possible_linebreaks(const uint16_t * s, size_t n, const char * encoding, char * p);

c_proto extern void u16_possible_linebreaks_v2(const uint16_t * s, size_t n, const char * encoding, char * p);

c_proto extern void libunistring_u16_possible_linebreaks_loop(const uint16_t * s, size_t n, const char * encoding, int cr, char * p);

c_pp "extern void abort(void) __attribute__((nothrow, cold, noreturn));"
c_proto extern void abort(void);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_pp "inline"
c_fn _Bool libunistring_memeq(const void * __s1, const void * __s2, size_t __n) {
  return !memcmp(__s1, __s2, __n);
}

c_pp "inline"
c_fn _Bool libunistring_streq(const char * __s1, const char * __s2) {
  return !strcmp(__s1, __s2);
}

c_pp "inline const char * libunistring__gl_strnul(const char *) __attribute__((pure, nonnull(1)));"
c_pp "inline"
c_proto const char * libunistring__gl_strnul(const char * string);

c_pp "inline"
c_fn const char * libunistring__gl_strnul(const char * string) {
  return string + strlen(string);
}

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

c_global extern const unsigned char libunistring_unilbrk_table[43][43];

c_fn static inline int streq9(const char * s1, const char * s2) {
  return libunistring_streq(s1 + 9, s2 + 9);
}

c_fn static inline int streq8(const char * s1, const char * s2, char s28) {
  if (s1[8] == s28) {
    if (s28 == 0)
      return 1;
    else
      return streq9(s1, s2);
  } else
    return 0;
}

c_fn static inline int streq7(const char * s1, const char * s2, char s27, char s28) {
  if (s1[7] == s27) {
    if (s27 == 0)
      return 1;
    else
      return streq8(s1, s2, s28);
  } else
    return 0;
}

c_fn static inline int streq6(const char * s1, const char * s2, char s26, char s27, char s28) {
  if (s1[6] == s26) {
    if (s26 == 0)
      return 1;
    else
      return streq7(s1, s2, s27, s28);
  } else
    return 0;
}

c_fn static inline int streq5(const char * s1, const char * s2, char s25, char s26, char s27, char s28) {
  if (s1[5] == s25) {
    if (s25 == 0)
      return 1;
    else
      return streq6(s1, s2, s26, s27, s28);
  } else
    return 0;
}

c_fn static inline int streq4(const char * s1, const char * s2, char s24, char s25, char s26, char s27, char s28) {
  if (s1[4] == s24) {
    if (s24 == 0)
      return 1;
    else
      return streq5(s1, s2, s25, s26, s27, s28);
  } else
    return 0;
}

c_fn static inline int streq3(const char * s1, const char * s2, char s23, char s24, char s25, char s26, char s27, char s28) {
  if (s1[3] == s23) {
    if (s23 == 0)
      return 1;
    else
      return streq4(s1, s2, s24, s25, s26, s27, s28);
  } else
    return 0;
}

c_fn static inline int streq2(const char * s1, const char * s2, char s22, char s23, char s24, char s25, char s26, char s27, char s28) {
  if (s1[2] == s22) {
    if (s22 == 0)
      return 1;
    else
      return streq3(s1, s2, s23, s24, s25, s26, s27, s28);
  } else
    return 0;
}

c_fn static inline int streq1(const char * s1, const char * s2, char s21, char s22, char s23, char s24, char s25, char s26, char s27, char s28) {
  if (s1[1] == s21) {
    if (s21 == 0)
      return 1;
    else
      return streq2(s1, s2, s22, s23, s24, s25, s26, s27, s28);
  } else
    return 0;
}

c_fn static inline int streq0(const char * s1, const char * s2, char s20, char s21, char s22, char s23, char s24, char s25, char s26, char s27, char s28) {
  if (s1[0] == s20) {
    if (s20 == 0)
      return 1;
    else
      return streq1(s1, s2, s21, s22, s23, s24, s25, s26, s27, s28);
  } else
    return 0;
}

c_fn static int is_cjk_encoding(const char * encoding) {
  if (0 || streq0(encoding, "EUC-JP", 'E', 'U', 'C', '-', 'J', 'P', 0, 0, 0) || streq0(encoding, "GB2312", 'G', 'B', '2', '3', '1', '2', 0, 0, 0) || streq0(encoding, "GBK", 'G', 'B', 'K', 0, 0, 0, 0, 0, 0) || streq0(encoding, "EUC-TW", 'E', 'U', 'C', '-', 'T', 'W', 0, 0, 0) || streq0(encoding, "BIG5", 'B', 'I', 'G', '5', 0, 0, 0, 0, 0) || streq0(encoding, "EUC-KR", 'E', 'U', 'C', '-', 'K', 'R', 0, 0, 0) || streq0(encoding, "CP949", 'C', 'P', '9', '4', '9', 0, 0, 0, 0) || streq0(encoding, "JOHAB", 'J', 'O', 'H', 'A', 'B', 0, 0, 0, 0))
    return 1;
  return 0;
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

c_fn void libunistring_u16_possible_linebreaks_loop(const uint16_t * s, size_t n, const char * encoding, int cr, char * p) {
  if (n > 0) {
    int LBP_AI_REPLACEMENT = (is_cjk_encoding(encoding) ? LBP_ID : LBP_AL1);
    memset(p, UC_BREAK_PROHIBITED, n);
    const uint16_t * s_end = s + n;
    const uint16_t * lookahead1_end;
    ucs4_t lookahead1_uc;
    int lookahead1_prop_ea;
    const uint16_t * lookahead2_end;
    ucs4_t lookahead2_uc;
    int lookahead2_prop_ea;
    lookahead1_end = s;
    lookahead1_end += u16_mbtouc_unsafe(&lookahead1_uc, lookahead1_end, s_end - lookahead1_end);
    lookahead1_prop_ea = unilbrkprop_lookup(lookahead1_uc);
    lookahead2_end = lookahead1_end;
    if (lookahead2_end < s_end) {
      lookahead2_end += u16_mbtouc_unsafe(&lookahead2_uc, lookahead2_end, s_end - lookahead2_end);
      lookahead2_prop_ea = unilbrkprop_lookup(lookahead2_uc);
    } else {
      lookahead2_uc = 65533;
      lookahead2_prop_ea = (((LBP_BK) << 1) | (0));
    }
    int preceding_prop = LBP_BK;
    int prev_prop = LBP_BK;
    int prev_ea = 0;
    int prev2_ea = 0;
    _Bool prev_initial_hyphen = 0;
    _Bool prev_nus = 0;
    int last_prop = LBP_BK;
    char * seen_space = ((void *)0);
    size_t ri_count = 0;
    do {
      size_t count = lookahead1_end - s;
      s = lookahead1_end;
      ucs4_t uc = lookahead1_uc;
      int prop_ea = lookahead1_prop_ea;
      int prop = ((prop_ea) >> 1);
      int ea = ((prop_ea) & 1);
      lookahead1_end = lookahead2_end;
      lookahead1_uc = lookahead2_uc;
      lookahead1_prop_ea = lookahead2_prop_ea;
      if (lookahead2_end < s_end) {
        lookahead2_end += u16_mbtouc_unsafe(&lookahead2_uc, lookahead2_end, s_end - lookahead2_end);
        lookahead2_prop_ea = unilbrkprop_lookup(lookahead2_uc);
      } else {
        lookahead2_uc = 65533;
        lookahead2_prop_ea = (((LBP_BK) << 1) | (0));
      }
      _Bool nus = (prev_prop == LBP_NU || (prev_nus && (prev_prop == LBP_SY || prev_prop == LBP_IS)));
      if (prop == LBP_BK || prop == LBP_LF || prop == LBP_CR) {
        *p = UC_BREAK_MANDATORY;
        if (prev_prop == cr && prop == LBP_LF)
          p[-1] = UC_BREAK_CR_BEFORE_LF;
        last_prop = LBP_BK;
        seen_space = ((void *)0);
      } else {
        switch (prop) {
        case LBP_AI:
          prop = LBP_AI_REPLACEMENT;
        break;
        case LBP_CB:
          prop = LBP_ID;
        break;
        case LBP_SA1:
        case LBP_XX:
          prop = LBP_AL1;
        break;
        }
        if (prop == LBP_SP) {
          *p = UC_BREAK_PROHIBITED;
          seen_space = p;
        } else
          if (prop == LBP_ZW) {
            *p = UC_BREAK_PROHIBITED;
            last_prop = LBP_ZW;
            seen_space = ((void *)0);
          } else
            if (prop == LBP_CM || prop == LBP_SA2 || prop == LBP_ZWJ) {
              if (last_prop == LBP_BK) {
                *p = UC_BREAK_PROHIBITED;
                last_prop = LBP_AL1;
                seen_space = ((void *)0);
              } else
                if (last_prop == LBP_ZW || (seen_space != ((void *)0) && !(last_prop == LBP_OP1 || last_prop == LBP_OP2) && !(last_prop == LBP_QU2))) {
                  *p = UC_BREAK_POSSIBLE;
                  last_prop = LBP_AL1;
                  seen_space = ((void *)0);
                } else {
                  *p = UC_BREAK_PROHIBITED;
                }
            } else {
              if (!(prop >= 0 && prop < (sizeof((libunistring_unilbrk_table))) / (sizeof((libunistring_unilbrk_table[0])))))
                abort();
              if (last_prop == LBP_BK) {
                *p = UC_BREAK_PROHIBITED;
              } else
                if (last_prop == LBP_ZW) {
                  *p = UC_BREAK_POSSIBLE;
                } else
                  if (preceding_prop == LBP_ZWJ) {
                    *p = UC_BREAK_PROHIBITED;
                  } else
                    if (prop == LBP_IS && prev_prop == LBP_SP && ((lookahead1_prop_ea) >> 1) == LBP_NU) {
                      *p = UC_BREAK_POSSIBLE;
                    } else
                      if (((prop == LBP_QU1 || prop == LBP_QU2 || prop == LBP_QU3) && (!prev_ea || !((lookahead1_prop_ea) & 1)) && prev_prop != LBP_SP) || ((prev_prop == LBP_QU1 || prev_prop == LBP_QU2 || prev_prop == LBP_QU3) && (!prev2_ea || !ea))) {
                        *p = UC_BREAK_PROHIBITED;
                      } else
                        if (prev_initial_hyphen && (prop == LBP_AL1 || prop == LBP_AL2 || prop == LBP_HL)) {
                          *p = UC_BREAK_PROHIBITED;
                        } else
                          if (prev_prop == LBP_HL_HY && prop != LBP_HL) {
                            *p = UC_BREAK_PROHIBITED;
                          } else
                            if ((prev_nus && (prev_prop == LBP_CL || prev_prop == LBP_CP1 || prev_prop == LBP_CP2) && (prop == LBP_PO || prop == LBP_PR)) || (nus && (prop == LBP_PO || prop == LBP_PR || prop == LBP_NU))) {
                              *p = UC_BREAK_PROHIBITED;
                            } else
                              if ((prev_prop == LBP_PO || prev_prop == LBP_PR) && (prop == LBP_OP1 || prop == LBP_OP2) && (((lookahead1_prop_ea) >> 1) == LBP_NU || (((lookahead1_prop_ea) >> 1) == LBP_IS && ((lookahead2_prop_ea) >> 1) == LBP_NU))) {
                                *p = UC_BREAK_PROHIBITED;
                              } else
                                if (prev_prop == LBP_AKLS_VI && (prop == LBP_AK || prop == LBP_AL2)) {
                                  *p = UC_BREAK_PROHIBITED;
                                } else
                                  if (((lookahead1_prop_ea) >> 1) == LBP_VF && (prop == LBP_AK || prop == LBP_AL2 || prop == LBP_AS) && (prev_prop == LBP_AK || prev_prop == LBP_AL2 || prev_prop == LBP_AS)) {
                                    *p = UC_BREAK_PROHIBITED;
                                  } else
                                    if (last_prop == LBP_IS && uc == 60) {
                                      *p = UC_BREAK_POSSIBLE;
                                    } else
                                      if (last_prop == LBP_RI && prop == LBP_RI) {
                                        *p = (seen_space != ((void *)0) || (ri_count % 2) == 0 ? UC_BREAK_POSSIBLE : UC_BREAK_PROHIBITED);
                                      } else {
                                        int this_prop = prop;
                                        if (prop == LBP_QU3) {
                                          switch (((lookahead1_prop_ea) >> 1)) {
                                          case LBP_BK:
                                          case LBP_CR:
                                          case LBP_LF:
                                          case LBP_SP:
                                          case LBP_GL:
                                          case LBP_WJ:
                                          case LBP_CL:
                                          case LBP_QU1:
                                          case LBP_QU2:
                                          case LBP_QU3:
                                          case LBP_CP1:
                                          case LBP_CP2:
                                          case LBP_EX:
                                          case LBP_IS:
                                          case LBP_SY:
                                          case LBP_ZW:
                                            break;
                                          default:
                                            this_prop = LBP_QU1;
                                          break;
                                          }
                                        }
                                        switch (libunistring_unilbrk_table[last_prop][this_prop]) {
                                        case 1:
                                          *p = UC_BREAK_POSSIBLE;
                                        break;
                                        case 2:
                                          *p = (seen_space != ((void *)0) ? UC_BREAK_POSSIBLE : UC_BREAK_PROHIBITED);
                                        break;
                                        case 3:
                                          *p = UC_BREAK_PROHIBITED;
                                        break;
                                        default:
                                          abort();
                                        }
                                      }
              if (prop == LBP_QU2) {
                switch (prev_prop) {
                case LBP_BK:
                case LBP_CR:
                case LBP_LF:
                case LBP_OP1:
                case LBP_OP2:
                case LBP_QU1:
                case LBP_QU2:
                case LBP_QU3:
                case LBP_GL:
                case LBP_SP:
                case LBP_ZW:
                  break;
                default:
                  prop = LBP_QU1;
                break;
                }
              }
              last_prop = prop;
              seen_space = ((void *)0);
            }
      }
      if (!((prop == LBP_CM || prop == LBP_ZWJ) && !(prev_prop == LBP_BK || prev_prop == LBP_LF || prev_prop == LBP_CR || prev_prop == LBP_SP || prev_prop == LBP_ZW))) {
        prev_initial_hyphen = (prop == LBP_HY || prop == LBP_HH) && (prev_prop == LBP_BK || prev_prop == LBP_CR || prev_prop == LBP_LF || prev_prop == LBP_SP || prev_prop == LBP_ZW || prev_prop == LBP_CB || prev_prop == LBP_GL);
        prev_prop = (prop == LBP_VI && (prev_prop == LBP_AK || prev_prop == LBP_AL2 || prev_prop == LBP_AS) ? LBP_AKLS_VI : prev_prop == LBP_HL && (prop == LBP_HY || prop == LBP_HH) ? LBP_HL_HY : prop);
        prev2_ea = prev_ea;
        prev_ea = ea;
        prev_nus = nus;
      }
      preceding_prop = prop;
      if (prop == LBP_RI)
        ri_count++;
      else
        ri_count = 0;
      p += count;
    } while (s < s_end);
  }
}

c_fn void u16_possible_linebreaks(const uint16_t * s, size_t n, const char * encoding, char * p) {
  libunistring_u16_possible_linebreaks_loop(s, n, encoding, -1, p);
}

c_fn void u16_possible_linebreaks_v2(const uint16_t * s, size_t n, const char * encoding, char * p) {
  libunistring_u16_possible_linebreaks_loop(s, n, encoding, LBP_CR, p);
}

c_tu_end sourceTU

end Libunistring.LibUnilbrk.U16PossibleLinebreaks
