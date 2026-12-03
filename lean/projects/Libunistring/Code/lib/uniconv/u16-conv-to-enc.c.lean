import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUniconv.U16ConvToEnc

open C99

c_tu_begin sourceTU "lib/uniconv/u16-conv-to-enc.c"


c_typedef long ptrdiff_t;

c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t ucs4_t;

c_enum iconv_ilseq_handler { iconveh_error, iconveh_question_mark, iconveh_escape_sequence, iconveh_replacement_character };

c_proto extern char * u16_conv_to_encoding(const char * tocode, enum iconv_ilseq_handler handler, const uint16_t * src, size_t srclen, size_t * offsets, char * resultbuf, size_t * lengthp);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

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

c_proto extern int libunistring_mem_iconveha(const char * src, size_t srclen, const char * from_codeset, const char * to_codeset, _Bool transliterate, enum iconv_ilseq_handler handler, size_t * offsets, char * * resultp, size_t * lengthp);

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

c_fn char * u16_conv_to_encoding(const char * tocode, enum iconv_ilseq_handler handler, const uint16_t * src, size_t srclen, size_t * offsets, char * resultbuf, size_t * lengthp) {
  if (srclen > (size_t)-1 / (sizeof(uint16_t))) {
    (*__errno_location()) = 12;
    return ((void *)0);
  }
  size_t * scaled_offsets;
  if (offsets != ((void *)0) && srclen > 0) {
    if (srclen > (size_t)-1 / ((sizeof(uint16_t)) * (sizeof(size_t)))) {
      (*__errno_location()) = 12;
      return ((void *)0);
    }
    scaled_offsets = (size_t *)malloc(srclen * (sizeof(uint16_t)) * (sizeof(size_t)));
    if (scaled_offsets == ((void *)0)) {
      (*__errno_location()) = 12;
      return ((void *)0);
    }
  } else
    scaled_offsets = ((void *)0);
  char * result = resultbuf;
  size_t length = *lengthp;
  if (libunistring_mem_iconveha((const char *)src, srclen * (sizeof(uint16_t)), "UTF-16LE", tocode, handler == iconveh_question_mark, handler, scaled_offsets, &result, &length) < 0) {
    int saved_errno = (*__errno_location());
    free(scaled_offsets);
    (*__errno_location()) = saved_errno;
    return ((void *)0);
  }
  if (offsets != ((void *)0)) {
    size_t i = 0;
    goto loop_hdr;
    loop_exit:
    free(scaled_offsets);
    goto after_offsets;
    loop_hdr:
    for (; ; i++) {
      if (!(i < srclen))
        goto loop_exit;
      offsets[i] = scaled_offsets[i * (sizeof(uint16_t))];
    }
  }
  after_offsets:
  ;
  if (result == ((void *)0)) {
    result = (char *)malloc(1);
    if (result == ((void *)0)) {
      (*__errno_location()) = 12;
      return ((void *)0);
    }
  }
  *lengthp = length;
  return result;
}

c_tu_end sourceTU

end Libunistring.LibUniconv.U16ConvToEnc
