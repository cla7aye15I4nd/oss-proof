import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnicase.UlcCasecmp

open C99

c_tu_begin sourceTU "lib/unicase/ulc-casecmp.c"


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

c_pp "extern uninorm_t uninorm_decomposing_form(uninorm_t) __attribute__((pure));"
c_proto extern uninorm_t uninorm_decomposing_form(uninorm_t nf);

c_proto extern uint8_t * u8_casefold(const uint8_t * s, size_t n, const char * iso639_language, uninorm_t nf, uint8_t * resultbuf, size_t * lengthp);

c_proto extern int ulc_casecmp(const char * s1, size_t n1, const char * s2, size_t n2, const char * iso639_language, uninorm_t nf, int * resultp);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_enum iconv_ilseq_handler { iconveh_error, iconveh_question_mark, iconveh_escape_sequence, iconveh_replacement_character };

c_proto extern const char * locale_charset(void);

c_proto extern uint8_t * u8_conv_from_encoding(const char * fromcode, enum iconv_ilseq_handler handler, const char * src, size_t srclen, size_t * offsets, uint8_t * resultbuf, size_t * lengthp);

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

c_pp "extern int u8_cmp2(const uint8_t *, size_t, const uint8_t *, size_t) __attribute__((pure));"
c_proto extern int u8_cmp2(const uint8_t * s1, size_t n1, const uint8_t * s2, size_t n2);

c_fn static uint8_t * ulc_u8_casefold(const char * s, size_t n, const char * iso639_language, uninorm_t nf, uint8_t * resultbuf, size_t * lengthp) {
  uint8_t convbuf[2048];
  size_t conv_length = (sizeof((convbuf))) / (sizeof(uint8_t));
  uint8_t * conv = u8_conv_from_encoding(locale_charset(), iconveh_error, s, n, ((void *)0), convbuf, &conv_length);
  if (conv == ((void *)0))
    return ((void *)0);
  uint8_t * result = u8_casefold(conv, conv_length, iso639_language, nf, resultbuf, lengthp);
  if (result == ((void *)0)) {
    if (conv != convbuf) {
      int saved_errno = (*__errno_location());
      free(conv);
      (*__errno_location()) = saved_errno;
    }
    return ((void *)0);
  }
  if (conv != convbuf)
    free(conv);
  return result;
}

c_fn int ulc_casecmp(const char * s1, size_t n1, const char * s2, size_t n2, const char * iso639_language, uninorm_t nf, int * resultp) {
  if (nf != ((void *)0))
    nf = uninorm_decomposing_form(nf);
  uint8_t buf1[2048];
  size_t norms1_length = (sizeof((buf1))) / (sizeof(uint8_t));
  uint8_t * norms1 = ulc_u8_casefold(s1, n1, iso639_language, nf, buf1, &norms1_length);
  if (norms1 == ((void *)0))
    return -1;
  uint8_t buf2[2048];
  size_t norms2_length = (sizeof((buf2))) / (sizeof(uint8_t));
  uint8_t * norms2 = ulc_u8_casefold(s2, n2, iso639_language, nf, buf2, &norms2_length);
  if (norms2 == ((void *)0)) {
    if (norms1 != buf1) {
      int saved_errno = (*__errno_location());
      free(norms1);
      (*__errno_location()) = saved_errno;
    }
    return -1;
  }
  int cmp = u8_cmp2(norms1, norms1_length, norms2, norms2_length);
  if (cmp > 0)
    cmp = 1;
  else
    if (cmp < 0)
      cmp = -1;
  if (norms2 != buf2)
    free(norms2);
  if (norms1 != buf1)
    free(norms1);
  *resultp = cmp;
  return 0;
}

c_tu_end sourceTU

end Libunistring.LibUnicase.UlcCasecmp
