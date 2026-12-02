import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnistr.U8Strspn

open C99

c_tu_begin sourceTU "lib/unistr/u8-strspn.c"


c_typedef long ptrdiff_t;

c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t ucs4_t;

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

c_pp "extern int u8_cmp(const uint8_t *, const uint8_t *, size_t) __attribute__((pure));"
c_proto extern int u8_cmp(const uint8_t * s1, const uint8_t * s2, size_t n);

c_proto extern int u8_strmbtouc(ucs4_t * puc, const uint8_t * s);

c_pp "extern size_t u8_strlen(const uint8_t *) __attribute__((pure));"
c_proto extern size_t u8_strlen(const uint8_t * s);

c_pp "extern uint8_t * u8_strchr(const uint8_t *, ucs4_t) __attribute__((pure));"
c_proto extern uint8_t * u8_strchr(const uint8_t * str, ucs4_t uc);

c_pp "extern size_t u8_strspn(const uint8_t *, const uint8_t *) __attribute__((pure));"
c_proto extern size_t u8_strspn(const uint8_t * str, const uint8_t * accept);

c_fn size_t u8_strspn(const uint8_t * str, const uint8_t * accept) {
  if (accept[0] == 0)
    return 0;
  {
    ucs4_t uc;
    int count = u8_strmbtouc(&uc, accept);
    if (count >= 0 && accept[count] == 0) {
      const uint8_t * ptr = str;
      for (; *ptr != 0; ptr += count)
        if (u8_cmp(ptr, accept, count) != 0)
          break;
      return ptr - str;
    }
  }
  {
    const uint8_t * ptr = str;
    for (; ; ) {
      ucs4_t uc;
      int count = u8_strmbtouc(&uc, ptr);
      if (count == 0)
        return ptr - str;
      if (count < 0)
        break;
      if (!(const uint8_t *)u8_strchr((accept), (uc)))
        return ptr - str;
      ptr += count;
    }
    return u8_strlen(str);
  }
}

c_tu_end sourceTU

end Libunistring.LibUnistr.U8Strspn
