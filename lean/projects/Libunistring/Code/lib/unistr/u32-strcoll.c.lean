import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnistr.U32Strcoll

open C99

c_tu_begin sourceTU "lib/unistr/u32-strcoll.c"


c_typedef long ptrdiff_t;

c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t ucs4_t;

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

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

c_pp "extern int u32_strcmp(const uint32_t *, const uint32_t *) __attribute__((pure));"
c_proto extern int u32_strcmp(const uint32_t * s1, const uint32_t * s2);

c_proto extern int u32_strcoll(const uint32_t * s1, const uint32_t * s2);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern int strcoll(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcoll(const char * __s1, const char * __s2);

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

c_enum iconv_ilseq_handler { iconveh_error, iconveh_question_mark, iconveh_escape_sequence, iconveh_replacement_character };

c_proto extern const char * locale_charset(void);

c_proto extern char * u32_strconv_to_encoding(const uint32_t * string, const char * tocode, enum iconv_ilseq_handler handler);

c_fn int u32_strcoll(const uint32_t * s1, const uint32_t * s2) {
  int final_errno = (*__errno_location());
  const char * encoding = locale_charset();
  char * sl1;
  char * sl2;
  int result;
  sl1 = u32_strconv_to_encoding(s1, encoding, iconveh_error);
  if (sl1 != ((void *)0)) {
    sl2 = u32_strconv_to_encoding(s2, encoding, iconveh_error);
    if (sl2 != ((void *)0)) {
      (*__errno_location()) = 0;
      result = strcoll(sl1, sl2);
      if ((*__errno_location()) == 0) {
        free(sl1);
        free(sl2);
        if (result == 0)
          result = u32_strcmp(s1, s2);
      } else {
        final_errno = (*__errno_location());
        free(sl1);
        free(sl2);
        result = u32_strcmp(s1, s2);
      }
    } else {
      final_errno = (*__errno_location());
      free(sl1);
      result = -1;
    }
  } else {
    final_errno = (*__errno_location());
    sl2 = u32_strconv_to_encoding(s2, encoding, iconveh_error);
    if (sl2 != ((void *)0)) {
      free(sl2);
      result = 1;
    } else {
      result = u32_strcmp(s1, s2);
    }
  }
  (*__errno_location()) = final_errno;
  return result;
}

c_tu_end sourceTU

end Libunistring.LibUnistr.U32Strcoll
