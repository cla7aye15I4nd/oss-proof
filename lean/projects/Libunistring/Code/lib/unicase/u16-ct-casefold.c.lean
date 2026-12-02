import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnicase.U16CtCasefold

open C99

c_tu_begin sourceTU "lib/unicase/u16-ct-casefold.c"


c_typedef unsigned long size_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t ucs4_t;

c_fwd struct unicode_normalization_form;

c_typedef const struct unicode_normalization_form * uninorm_t;

c_global extern const struct unicode_normalization_form uninorm_nfd;

c_pp "extern uninorm_t uninorm_decomposing_form(uninorm_t) __attribute__((pure));"
c_proto extern uninorm_t uninorm_decomposing_form(uninorm_t nf);

c_proto extern uint16_t * u16_normalize(uninorm_t nf, const uint16_t * s, size_t n, uint16_t * resultbuf, size_t * lengthp);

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

c_proto extern uint16_t * u16_ct_casefold(const uint16_t * s, size_t n, casing_prefix_context_t prefix_context, casing_suffix_context_t suffix_context, const char * iso639_language, uninorm_t nf, uint16_t * resultbuf, size_t * lengthp);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_proto extern uint16_t * libunistring_u16_casemap(const uint16_t * s, size_t n, casing_prefix_context_t prefix_context, casing_suffix_context_t suffix_context, const char * iso639_language, ucs4_t (*single_character_map)(ucs4_t), size_t offset_in_rule, uninorm_t nf, uint16_t * resultbuf, size_t * lengthp);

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

c_proto extern ucs4_t libunistring_uc_tocasefold(ucs4_t uc);

c_fn uint16_t * u16_ct_casefold(const uint16_t * s, size_t n, casing_prefix_context_t prefix_context, casing_suffix_context_t suffix_context, const char * iso639_language, uninorm_t nf, uint16_t * resultbuf, size_t * lengthp) {
  if (nf == ((void *)0))
    return libunistring_u16_casemap(s, n, prefix_context, suffix_context, iso639_language, libunistring_uc_tocasefold, __builtin_offsetof(struct special_casing_rule, casefold), ((void *)0), resultbuf, lengthp);
  else {
    uninorm_t nfd = uninorm_decomposing_form(nf);
    int repeat = (((*(const unsigned int *)(nf) >> 0) & 1) ? 2 : 1);
    uint16_t tmpbuf1[1024];
    size_t tmp1_length = (sizeof((tmpbuf1))) / (sizeof(uint16_t));
    uint16_t * tmp1 = u16_normalize((&uninorm_nfd), s, n, tmpbuf1, &tmp1_length);
    if (tmp1 == ((void *)0))
      return ((void *)0);
    do {
      uint16_t tmpbuf2[1024];
      size_t tmp2_length = (sizeof((tmpbuf2))) / (sizeof(uint16_t));
      uint16_t * tmp2 = libunistring_u16_casemap(tmp1, tmp1_length, prefix_context, suffix_context, iso639_language, libunistring_uc_tocasefold, __builtin_offsetof(struct special_casing_rule, casefold), ((void *)0), tmpbuf2, &tmp2_length);
      if (tmp2 == ((void *)0)) {
        int saved_errno = (*__errno_location());
        if (tmp1 != tmpbuf1)
          free(tmp1);
        (*__errno_location()) = saved_errno;
        return ((void *)0);
      }
      if (tmp1 != tmpbuf1)
        free(tmp1);
      if (repeat > 1) {
        tmp1_length = (sizeof((tmpbuf1))) / (sizeof(uint16_t));
        tmp1 = u16_normalize(nfd, tmp2, tmp2_length, tmpbuf1, &tmp1_length);
      } else
        tmp1 = u16_normalize(nf, tmp2, tmp2_length, resultbuf, lengthp);
      if (tmp1 == ((void *)0)) {
        int saved_errno = (*__errno_location());
        if (tmp2 != tmpbuf2)
          free(tmp2);
        (*__errno_location()) = saved_errno;
        return ((void *)0);
      }
      if (tmp2 != tmpbuf2)
        free(tmp2);
    } while (.-repeat > 0);
    return tmp1;
  }
}

c_tu_end sourceTU

end Libunistring.LibUnicase.U16CtCasefold
