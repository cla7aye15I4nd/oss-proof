import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUniwbrk.U16Wordbreaks

open C99

c_tu_begin sourceTU "lib/uniwbrk/u16-wordbreaks.c"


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
  WBP_OTHER = 0,
  WBP_CR = 11,
  WBP_LF = 12,
  WBP_NEWLINE = 10,
  WBP_EXTEND = 8,
  WBP_FORMAT = 9,
  WBP_KATAKANA = 1,
  WBP_ALETTER = 2,
  WBP_MIDNUMLET = 3,
  WBP_MIDLETTER = 4,
  WBP_MIDNUM = 5,
  WBP_NUMERIC = 6,
  WBP_EXTENDNUMLET = 7,
  WBP_RI = 13,
  WBP_DQ = 14,
  WBP_SQ = 15,
  WBP_HL = 16,
  WBP_ZWJ = 17,
  WBP_EB = 18,
  WBP_EM = 19,
  WBP_GAZ = 20,
  WBP_EBG = 21,
  WBP_WSS = 22
};

c_pp "extern int uc_wordbreak_property(ucs4_t) __attribute__((const));"
c_proto extern int uc_wordbreak_property(ucs4_t uc);

c_proto extern void u16_wordbreaks(const uint16_t * s, size_t n, char * p);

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

c_pp "extern _Bool uc_is_property_extended_pictographic(ucs4_t) __attribute__((const));"
c_proto extern _Bool uc_is_property_extended_pictographic(ucs4_t uc);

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

c_global extern const int libunistring_uniwbrk_prop_index[23];

c_global extern const unsigned char libunistring_uniwbrk_table[12][12];

c_fn void u16_wordbreaks(const uint16_t * s, size_t n, char * p) {
  if (n > 0) {
    const uint16_t * s_end = s + n;
    int last_char_prop = -1;
    int last_compchar_prop = -1;
    char * last_compchar_ptr = ((void *)0);
    int secondlast_compchar_prop = -1;
    size_t ri_count = 0;
    memset(p, 0, n);
    while (s < s_end) {
      ucs4_t uc;
      int count = u16_mbtouc_unsafe(&uc, s, s_end - s);
      int prop = uc_wordbreak_property(uc);
      if (last_char_prop >= 0) {
        if (last_char_prop == WBP_CR && prop == WBP_LF)
          ;
        else
          if ((last_char_prop == WBP_CR || last_char_prop == WBP_LF || last_char_prop == WBP_NEWLINE) || (prop == WBP_CR || prop == WBP_LF || prop == WBP_NEWLINE))
            *p = 1;
          else
            if (last_char_prop == WBP_ZWJ && uc_is_property_extended_pictographic(uc))
              ;
            else
              if (last_char_prop == WBP_WSS && prop == WBP_WSS)
                ;
              else
                if (prop == WBP_EXTEND || prop == WBP_FORMAT || prop == WBP_ZWJ)
                  ;
                else {
                  if (((prop == WBP_ALETTER || prop == WBP_HL) && (last_compchar_prop == WBP_MIDLETTER || last_compchar_prop == WBP_MIDNUMLET || last_compchar_prop == WBP_SQ) && (secondlast_compchar_prop == WBP_ALETTER || secondlast_compchar_prop == WBP_HL)) || (prop == WBP_NUMERIC && (last_compchar_prop == WBP_MIDNUM || last_compchar_prop == WBP_MIDNUMLET || last_compchar_prop == WBP_SQ) && secondlast_compchar_prop == WBP_NUMERIC) || (prop == WBP_HL && last_compchar_prop == WBP_DQ && secondlast_compchar_prop == WBP_HL)) {
                    *last_compchar_ptr = 0;
                  } else
                    if (last_compchar_prop == WBP_RI && prop == WBP_RI) {
                      if (ri_count % 2 == 0)
                        *p = 1;
                    } else
                      if (last_compchar_prop == WBP_EXTEND || last_compchar_prop == WBP_FORMAT)
                        *p = 1;
                      else {
                        int last_compchar_index = libunistring_uniwbrk_prop_index[last_compchar_prop];
                        int index = libunistring_uniwbrk_prop_index[prop];
                        if (last_compchar_index < 0 || index < 0)
                          *p = 1;
                        else
                          if (libunistring_uniwbrk_table[last_compchar_index][index])
                            *p = 1;
                      }
                }
      }
      last_char_prop = prop;
      if (last_compchar_prop < 0 || last_compchar_prop == WBP_CR || last_compchar_prop == WBP_LF || last_compchar_prop == WBP_NEWLINE || !(prop == WBP_EXTEND || prop == WBP_FORMAT || prop == WBP_ZWJ)) {
        secondlast_compchar_prop = last_compchar_prop;
        last_compchar_prop = prop;
        last_compchar_ptr = p;
        if (prop == WBP_RI)
          ri_count++;
        else
          ri_count = 0;
      }
      s += count;
      p += count;
    }
  }
}

c_tu_end sourceTU

end Libunistring.LibUniwbrk.U16Wordbreaks
