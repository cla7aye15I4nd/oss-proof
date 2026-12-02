import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnicase.U16IsCased

open C99

c_tu_begin sourceTU "lib/unicase/u16-is-cased.c"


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

c_global extern const struct unicode_normalization_form uninorm_nfd;

c_proto extern uint16_t * u16_normalize(uninorm_t nf, const uint16_t * s, size_t n, uint16_t * resultbuf, size_t * lengthp);

c_proto extern uint16_t * u16_toupper(const uint16_t * s, size_t n, const char * iso639_language, uninorm_t nf, uint16_t * resultbuf, size_t * lengthp);

c_proto extern uint16_t * u16_tolower(const uint16_t * s, size_t n, const char * iso639_language, uninorm_t nf, uint16_t * resultbuf, size_t * lengthp);

c_proto extern uint16_t * u16_totitle(const uint16_t * s, size_t n, const char * iso639_language, uninorm_t nf, uint16_t * resultbuf, size_t * lengthp);

c_proto extern int u16_is_cased(const uint16_t * s, size_t n, const char * iso639_language, _Bool * resultp);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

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

c_pp "extern int u16_cmp(const uint16_t *, const uint16_t *, size_t) __attribute__((pure));"
c_proto extern int u16_cmp(const uint16_t * s1, const uint16_t * s2, size_t n);

c_fn int u16_is_cased(const uint16_t * s, size_t n, const char * iso639_language, _Bool * resultp) {
  uint16_t normsbuf[1024];
  size_t norms_length = (sizeof((normsbuf))) / (sizeof(uint16_t));
  uint16_t * norms = u16_normalize((&uninorm_nfd), s, n, normsbuf, &norms_length);
  if (norms == ((void *)0))
    return -1;
  uint16_t mappedbuf[1024];
  size_t mapped_length = (sizeof((mappedbuf))) / (sizeof(uint16_t));
  uint16_t * mapped_toupper = u16_toupper(norms, norms_length, iso639_language, ((void *)0), mappedbuf, &mapped_length);
  if (mapped_toupper == ((void *)0))
    goto fail;
  if (!(mapped_length == norms_length && u16_cmp(mapped_toupper, norms, norms_length) == 0)) {
    if (mapped_toupper != mappedbuf)
      free(mapped_toupper);
    goto yes;
  }
  uint16_t * mapped_tolower = u16_tolower(norms, norms_length, iso639_language, ((void *)0), mapped_toupper, &mapped_length);
  if (mapped_tolower == ((void *)0)) {
    if (mapped_toupper != mappedbuf) {
      int saved_errno = (*__errno_location());
      free(mapped_toupper);
      (*__errno_location()) = saved_errno;
    }
    goto fail;
  }
  if (mapped_toupper != mapped_tolower && mapped_toupper != mappedbuf)
    free(mapped_toupper);
  if (!(mapped_length == norms_length && u16_cmp(mapped_tolower, norms, norms_length) == 0)) {
    if (mapped_tolower != mappedbuf)
      free(mapped_tolower);
    goto yes;
  }
  uint16_t * mapped_totitle = u16_totitle(norms, norms_length, iso639_language, ((void *)0), mapped_tolower, &mapped_length);
  if (mapped_totitle == ((void *)0)) {
    if (mapped_tolower != mappedbuf) {
      int saved_errno = (*__errno_location());
      free(mapped_tolower);
      (*__errno_location()) = saved_errno;
    }
    goto fail;
  }
  if (mapped_tolower != mapped_totitle && mapped_tolower != mappedbuf)
    free(mapped_tolower);
  if (!(mapped_length == norms_length && u16_cmp(mapped_totitle, norms, norms_length) == 0)) {
    if (mapped_totitle != mappedbuf)
      free(mapped_totitle);
    goto yes;
  }
  if (mapped_totitle != mappedbuf)
    free(mapped_totitle);
  if (norms != normsbuf)
    free(norms);
  *resultp = 0;
  return 0;
  yes:
  if (norms != normsbuf)
    free(norms);
  *resultp = 1;
  return 0;
  fail:
  if (norms != normsbuf) {
    int saved_errno = (*__errno_location());
    free(norms);
    (*__errno_location()) = saved_errno;
  }
  return -1;
}

c_tu_end sourceTU

end Libunistring.LibUnicase.U16IsCased
