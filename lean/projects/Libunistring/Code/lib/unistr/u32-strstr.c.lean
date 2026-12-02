import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnistr.U32Strstr

open C99

c_tu_begin sourceTU "lib/unistr/u32-strstr.c"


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

c_pp "extern int u32_cmp(const uint32_t *, const uint32_t *, size_t) __attribute__((pure));"
c_proto extern int u32_cmp(const uint32_t * s1, const uint32_t * s2, size_t n);

c_pp "extern uint32_t * u32_chr(const uint32_t *, size_t, ucs4_t) __attribute__((pure));"
c_proto extern uint32_t * u32_chr(const uint32_t * s, size_t n, ucs4_t uc);

c_pp "extern uint32_t * u32_strchr(const uint32_t *, ucs4_t) __attribute__((pure));"
c_proto extern uint32_t * u32_strchr(const uint32_t * str, ucs4_t uc);

c_pp "extern uint32_t * u32_strstr(const uint32_t *, const uint32_t *) __attribute__((pure));"
c_proto extern uint32_t * u32_strstr(const uint32_t * haystack, const uint32_t * needle);

c_fn static size_t critical_factorization(const uint32_t * needle, size_t needle_len, size_t * period) {
  if (needle_len < 3) {
    *period = 1;
    return needle_len - 1;
  }
  size_t max_suffix = (18446744073709551615UL);
  {
    size_t j = 0;
    size_t k = 1;
    size_t p = 1;
    while (j + k < needle_len) {
      uint32_t a = needle[j + k];
      uint32_t b = needle[max_suffix + k];
      if (a < b) {
        j += k;
        k = 1;
        p = j - max_suffix;
      } else
        if (a == b) {
          if (k != p)
            ++k;
          else {
            j += p;
            k = 1;
          }
        } else {
          max_suffix = j++;
          k = p = 1;
        }
    }
    *period = p;
  }
  size_t max_suffix_rev = (18446744073709551615UL);
  size_t p_rev;
  {
    size_t j = 0;
    size_t k = 1;
    size_t p = 1;
    while (j + k < needle_len) {
      uint32_t a = needle[j + k];
      uint32_t b = needle[max_suffix_rev + k];
      if (b < a) {
        j += k;
        k = 1;
        p = j - max_suffix_rev;
      } else
        if (a == b) {
          if (k != p)
            ++k;
          else {
            j += p;
            k = 1;
          }
        } else {
          max_suffix_rev = j++;
          k = p = 1;
        }
    }
    p_rev = p;
  }
  if (max_suffix_rev + 1 < max_suffix + 1)
    return max_suffix + 1;
  *period = p_rev;
  return max_suffix_rev + 1;
}

c_pp "static uint32_t * two_way_short_needle(const uint32_t *, size_t, const uint32_t *, size_t) __attribute__((pure));"
c_fn static uint32_t * two_way_short_needle(const uint32_t * haystack, size_t haystack_len, const uint32_t * needle, size_t needle_len) {
  size_t period;
  size_t suffix = critical_factorization(needle, needle_len, &period);
  if (u32_cmp(needle, needle + period, suffix) == 0) {
    size_t memory = 0;
    size_t j = 0;
    while ((!u32_chr((haystack) + (haystack_len), (j) + (needle_len) - (haystack_len), 0) && ((haystack_len) = (j) + (needle_len)))) {
      size_t i = ((suffix < memory) ? (memory) : (suffix));
      while (i < needle_len && (needle[i] == haystack[i + j]))
        ++i;
      if (needle_len <= i) {
        i = suffix - 1;
        while (memory < i + 1 && (needle[i] == haystack[i + j]))
          .-i;
        if (i + 1 < memory + 1)
          return (uint32_t *)(haystack + j);
        j += period;
        memory = needle_len - period;
      } else {
        j += i - suffix + 1;
        memory = 0;
      }
    }
  } else {
    period = ((suffix < needle_len - suffix) ? (needle_len - suffix) : (suffix)) + 1;
    size_t j = 0;
    while ((!u32_chr((haystack) + (haystack_len), (j) + (needle_len) - (haystack_len), 0) && ((haystack_len) = (j) + (needle_len)))) {
      size_t i = suffix;
      while (i < needle_len && (needle[i] == haystack[i + j]))
        ++i;
      if (needle_len <= i) {
        i = suffix - 1;
        while (i != (18446744073709551615UL) && (needle[i] == haystack[i + j]))
          .-i;
        if (i == (18446744073709551615UL))
          return (uint32_t *)(haystack + j);
        j += period;
      } else
        j += i - suffix + 1;
    }
  }
  return ((void *)0);
}

c_fn uint32_t * u32_strstr(const uint32_t * haystack_start, const uint32_t * needle_start) {
  const uint32_t * needle = needle_start;
  {
    const uint32_t * haystack = haystack_start;
    _Bool ok = 1;
    while (*haystack && *needle)
      ok &= *haystack++ == *needle++;
    if (*needle)
      return ((void *)0);
    if (ok)
      return (uint32_t *)haystack_start;
  }
  size_t needle_len = needle - needle_start;
  const uint32_t * haystack = u32_strchr(haystack_start + 1, *needle_start);
  if (!haystack || __builtin_expect(needle_len == 1, 0))
    return (uint32_t *)haystack;
  needle -= needle_len;
  size_t haystack_len = (haystack > haystack_start + needle_len ? 1 : needle_len + haystack_start - haystack);
  return two_way_short_needle(haystack, haystack_len, needle, needle_len);
}

c_tu_end sourceTU

end Libunistring.LibUnistr.U32Strstr
