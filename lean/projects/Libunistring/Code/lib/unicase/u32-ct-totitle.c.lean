import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnicase.U32CtTotitle

open C99

c_tu_begin sourceTU "lib/unicase/u32-ct-totitle.c"


c_typedef long ptrdiff_t;

c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t ucs4_t;

c_fwd struct unicode_normalization_form;

c_typedef const struct unicode_normalization_form * uninorm_t;

c_proto extern uint32_t * u32_normalize(uninorm_t nf, const uint32_t * s, size_t n, uint32_t * resultbuf, size_t * lengthp);

c_pp "extern ucs4_t uc_tolower(ucs4_t) __attribute__((const));"
c_proto extern ucs4_t uc_tolower(ucs4_t uc);

c_pp "extern ucs4_t uc_totitle(ucs4_t) __attribute__((const));"
c_proto extern ucs4_t uc_totitle(ucs4_t uc);

c_struct casing_prefix_context {
  uint32_t last_char_except_ignorable;
  uint32_t last_char_normal_or_above;
};

c_typedef struct casing_prefix_context casing_prefix_context_t;

c_struct casing_suffix_context {
  uint32_t first_char_except_ignorable;
  uint32_t bits;
};

c_typedef struct casing_suffix_context casing_suffix_context_t;

c_proto extern uint32_t * u32_ct_totitle(const uint32_t * s, size_t n, casing_prefix_context_t prefix_context, casing_suffix_context_t suffix_context, const char * iso639_language, uninorm_t nf, uint32_t * resultbuf, size_t * lengthp);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void * realloc(void *, size_t) __attribute__((nothrow));"
c_proto extern void * realloc(void * __ptr, size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_pp "extern void abort(void) __attribute__((nothrow, cold, noreturn));"
c_proto extern void abort(void);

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

c_proto extern uint32_t * u32_cpy(uint32_t * dest, const uint32_t * src, size_t n);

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

c_pp "extern _Bool uc_is_property_soft_dotted(ucs4_t) __attribute__((const));"
c_proto extern _Bool uc_is_property_soft_dotted(ucs4_t uc);

c_proto extern void u32_wordbreaks(const uint32_t * s, size_t n, char * p);

c_pp "extern _Bool libunistring_uc_is_cased(ucs4_t) __attribute__((const));"
c_proto extern _Bool libunistring_uc_is_cased(ucs4_t uc);

c_pp "extern _Bool libunistring_uc_is_case_ignorable(ucs4_t) __attribute__((const));"
c_proto extern _Bool libunistring_uc_is_case_ignorable(ucs4_t uc);

c_enum {
  SCC_ALWAYS = 0,
  SCC_FINAL_SIGMA = 1,
  SCC_AFTER_SOFT_DOTTED = 2,
  SCC_MORE_ABOVE = 3,
  SCC_BEFORE_DOT = 4,
  SCC_AFTER_I = 5
};

c_struct special_casing_rule {
  char code[3];
  unsigned int has_next : 1;
  int context : 7;
  char language[2];
  unsigned int upper[3];
  unsigned int lower[3];
  unsigned int title[3];
  unsigned int casefold[3];
};

c_proto extern const struct special_casing_rule * libunistring_gl_unicase_special_lookup(const char * str, size_t len);

c_fn uint32_t * u32_ct_totitle(const uint32_t * s, size_t n, casing_prefix_context_t prefix_context, casing_suffix_context_t suffix_context, const char * iso639_language, uninorm_t nf, uint32_t * resultbuf, size_t * lengthp) {
  uint32_t * result;
  size_t allocated;
  if (nf != ((void *)0) || resultbuf == ((void *)0)) {
    result = ((void *)0);
    allocated = 0;
  } else {
    result = resultbuf;
    allocated = *lengthp;
  }
  size_t length = 0;
  char * wordbreaks;
  if (n > 0) {
    wordbreaks = (char *)malloc(n);
    if (wordbreaks == ((void *)0)) {
      (*__errno_location()) = 12;
      goto fail2;
    }
    u32_wordbreaks(s, n, wordbreaks);
  } else
    wordbreaks = ((void *)0);
  {
    const uint32_t * s_end = s + n;
    const char * wp = wordbreaks;
    _Bool in_word_first_part = 1;
    ucs4_t last_char_except_ignorable = prefix_context.last_char_except_ignorable;
    ucs4_t last_char_normal_or_above = prefix_context.last_char_normal_or_above;
    while (s < s_end) {
      ucs4_t uc;
      int count = u32_mbtouc_unsafe(&uc, s, s_end - s);
      if (*wp)
        in_word_first_part = 1;
      ucs4_t (*single_character_map)(ucs4_t);
      size_t offset_in_rule;
      if (in_word_first_part) {
        if (libunistring_uc_is_cased(uc)) {
          single_character_map = uc_totitle;
          offset_in_rule = __builtin_offsetof(struct special_casing_rule, title);
          in_word_first_part = 0;
        } else {
          single_character_map = ((void *)0);
          offset_in_rule = 0;
        }
      } else {
        single_character_map = uc_tolower;
        offset_in_rule = __builtin_offsetof(struct special_casing_rule, lower);
      }
      ucs4_t mapped_uc[3];
      unsigned int mapped_count;
      if (single_character_map == ((void *)0)) {
        mapped_uc[0] = uc;
        mapped_count = 1;
        goto found_mapping;
      }
      if (uc < 65536) {
        char code[3];
        code[0] = (uc >> 12) & 255;
        code[1] = (uc >> 4) & 255;
        for (code[2] = ((uc & 15) << 4); ; code[2]++) {
          const struct special_casing_rule * rule = libunistring_gl_unicase_special_lookup(code, 3);
          if (rule == ((void *)0))
            break;
          if (rule->language[0] == '\x00' || (iso639_language != ((void *)0) && iso639_language[0] == rule->language[0] && iso639_language[1] == rule->language[1])) {
            int context = rule->context;
            if (context < 0)
              context = -context;
            _Bool applies;
            switch (context) {
            case SCC_ALWAYS:
              applies = 1;
            break;
            case SCC_FINAL_SIGMA:
              applies = libunistring_uc_is_cased(last_char_except_ignorable);
            if (applies) {
              const uint32_t * s2 = s + count;
              for (; ; ) {
                if (s2 < s_end) {
                  ucs4_t uc2;
                  int count2 = u32_mbtouc_unsafe(&uc2, s2, s_end - s2);
                  if (!libunistring_uc_is_case_ignorable(uc2)) {
                    applies = !libunistring_uc_is_cased(uc2);
                    break;
                  }
                  s2 += count2;
                } else {
                  applies = !libunistring_uc_is_cased(suffix_context.first_char_except_ignorable);
                  break;
                }
              }
            }
            break;
            case SCC_AFTER_SOFT_DOTTED:
              applies = uc_is_property_soft_dotted(last_char_normal_or_above);
            break;
            case SCC_MORE_ABOVE:
              {
                const uint32_t * s2 = s + count;
                applies = 0;
                for (; ; ) {
                  if (s2 < s_end) {
                    ucs4_t uc2;
                    int count2 = u32_mbtouc_unsafe(&uc2, s2, s_end - s2);
                    int ccc = uc_combining_class(uc2);
                    if (ccc == UC_CCC_A) {
                      applies = 1;
                      break;
                    }
                    if (ccc == UC_CCC_NR)
                      break;
                    s2 += count2;
                  } else {
                    applies = ((suffix_context.bits & 1) != 0);
                    break;
                  }
                }
              }
            break;
            case SCC_BEFORE_DOT:
              {
                const uint32_t * s2 = s + count;
                applies = 0;
                for (; ; ) {
                  if (s2 < s_end) {
                    ucs4_t uc2;
                    int count2 = u32_mbtouc_unsafe(&uc2, s2, s_end - s2);
                    if (uc2 == 775) {
                      applies = 1;
                      break;
                    }
                    {
                      int ccc = uc_combining_class(uc2);
                      if (ccc == UC_CCC_A || ccc == UC_CCC_NR)
                        break;
                    }
                    s2 += count2;
                  } else {
                    applies = ((suffix_context.bits & 2) != 0);
                    break;
                  }
                }
              }
            break;
            case SCC_AFTER_I:
              applies = (last_char_normal_or_above == 'I');
            break;
            default:
              abort();
            }
            if (rule->context < 0)
              applies = !applies;
            if (applies) {
              const unsigned int * mapped_in_rule = (const unsigned int *)((const char *)rule + offset_in_rule);
              if (mapped_in_rule[0] == 0)
                mapped_count = 0;
              else {
                mapped_uc[0] = mapped_in_rule[0];
                if (mapped_in_rule[1] == 0)
                  mapped_count = 1;
                else {
                  mapped_uc[1] = mapped_in_rule[1];
                  if (mapped_in_rule[2] == 0)
                    mapped_count = 2;
                  else {
                    mapped_uc[2] = mapped_in_rule[2];
                    mapped_count = 3;
                  }
                }
              }
              goto found_mapping;
            }
          }
          if (!rule->has_next)
            break;
        }
      }
      mapped_uc[0] = single_character_map(uc);
      mapped_count = 1;
      found_mapping:
      {
        unsigned int i = 0;
        for (; i < mapped_count; i++) {
          ucs4_t muc = mapped_uc[i];
          if (length < allocated) {
            int ret = u32_uctomb(result + length, muc, allocated - length);
            if (ret == -1) {
              (*__errno_location()) = 22;
              goto fail1;
            }
            if (ret >= 0) {
              length += ret;
              goto done_appending;
            }
          }
          {
            size_t old_allocated = allocated;
            size_t new_allocated = 2 * old_allocated;
            if (new_allocated < 64)
              new_allocated = 64;
            if (new_allocated < old_allocated)
              abort();
            {
              uint32_t * larger_result;
              if (result == ((void *)0)) {
                larger_result = (uint32_t *)malloc(new_allocated * (sizeof(uint32_t)));
                if (larger_result == ((void *)0)) {
                  (*__errno_location()) = 12;
                  goto fail1;
                }
              } else
                if (result == resultbuf) {
                  larger_result = (uint32_t *)malloc(new_allocated * (sizeof(uint32_t)));
                  if (larger_result == ((void *)0)) {
                    (*__errno_location()) = 12;
                    goto fail1;
                  }
                  u32_cpy(larger_result, resultbuf, length);
                } else {
                  larger_result = (uint32_t *)realloc(result, new_allocated * (sizeof(uint32_t)));
                  if (larger_result == ((void *)0)) {
                    (*__errno_location()) = 12;
                    goto fail1;
                  }
                }
              result = larger_result;
              allocated = new_allocated;
              {
                int ret = u32_uctomb(result + length, muc, allocated - length);
                if (ret == -1) {
                  (*__errno_location()) = 22;
                  goto fail1;
                }
                if (ret < 0)
                  abort();
                length += ret;
                goto done_appending;
              }
            }
          }
          done_appending:
          ;
        }
      }
      if (!libunistring_uc_is_case_ignorable(uc))
        last_char_except_ignorable = uc;
      {
        int ccc = uc_combining_class(uc);
        if (ccc == UC_CCC_A || ccc == UC_CCC_NR)
          last_char_normal_or_above = uc;
      }
      s += count;
      wp += count;
    }
  }
  free(wordbreaks);
  if (nf != ((void *)0)) {
    uint32_t * normalized_result = u32_normalize(nf, result, length, resultbuf, lengthp);
    if (normalized_result == ((void *)0))
      goto fail2;
    free(result);
    return normalized_result;
  }
  if (length == 0) {
    if (result == ((void *)0)) {
      result = (uint32_t *)malloc(1);
      if (result == ((void *)0)) {
        (*__errno_location()) = 12;
        goto fail2;
      }
    }
  } else
    if (result != resultbuf && length < allocated) {
      uint32_t * memory = (uint32_t *)realloc(result, length * (sizeof(uint32_t)));
      if (memory != ((void *)0))
        result = memory;
    }
  *lengthp = length;
  return result;
  fail1:
  {
    int saved_errno = (*__errno_location());
    free(wordbreaks);
    (*__errno_location()) = saved_errno;
  }
  fail2:
  if (result != resultbuf) {
    int saved_errno = (*__errno_location());
    free(result);
    (*__errno_location()) = saved_errno;
  }
  return ((void *)0);
}

c_tu_end sourceTU

end Libunistring.LibUnicase.U32CtTotitle
