import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libidn2.Lib.Register

open C99

c_tu_begin sourceTU "lib/register.c"


c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

c_typedef unsigned long size_t;

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern char * strdup(const char *) __attribute__((nothrow, malloc, nonnull(1)));"
c_proto extern char * strdup(const char * __s);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_typedef long ptrdiff_t;

c_proto extern void free(void * arg0);

c_pp "inline"
c_fn _Bool memeq(const void * __s1, const void * __s2, size_t __n) {
  return !memcmp(__s1, __s2, __n);
}

c_pp "inline"
c_fn _Bool streq(const char * __s1, const char * __s2) {
  return !strcmp(__s1, __s2);
}

c_enum {
  IDN2_NFC_INPUT = 1,
  IDN2_ALABEL_ROUNDTRIP = 2,
  IDN2_TRANSITIONAL = 4,
  IDN2_NONTRANSITIONAL = 8,
  IDN2_ALLOW_UNASSIGNED = 16,
  IDN2_USE_STD3_ASCII_RULES = 32,
  IDN2_NO_TR46 = 64,
  IDN2_NO_ALABEL_ROUNDTRIP = 128
};

c_pp "extern int idn2_register_u8(const uint8_t *, const uint8_t *, uint8_t **, int) __attribute__((visibility(\"default\")));"
c_proto extern int idn2_register_u8(const uint8_t * ulabel, const uint8_t * alabel, uint8_t * * insertname, int flags);

c_pp "extern int idn2_register_ul(const char *, const char *, char **, int) __attribute__((visibility(\"default\")));"
c_proto extern int idn2_register_ul(const char * ulabel, const char * alabel, char * * insertname, int flags);

c_enum {
  IDN2_OK = 0,
  IDN2_MALLOC = -100,
  IDN2_NO_CODESET = -101,
  IDN2_ICONV_FAIL = -102,
  IDN2_ENCODING_ERROR = -200,
  IDN2_NFC = -201,
  IDN2_PUNYCODE_BAD_INPUT = -202,
  IDN2_PUNYCODE_BIG_OUTPUT = -203,
  IDN2_PUNYCODE_OVERFLOW = -204,
  IDN2_TOO_BIG_DOMAIN = -205,
  IDN2_TOO_BIG_LABEL = -206,
  IDN2_INVALID_ALABEL = -207,
  IDN2_UALABEL_MISMATCH = -208,
  IDN2_INVALID_FLAGS = -209,
  IDN2_NOT_NFC = -300,
  IDN2_2HYPHEN = -301,
  IDN2_HYPHEN_STARTEND = -302,
  IDN2_LEADING_COMBINING = -303,
  IDN2_DISALLOWED = -304,
  IDN2_CONTEXTJ = -305,
  IDN2_CONTEXTJ_NO_RULE = -306,
  IDN2_CONTEXTO = -307,
  IDN2_CONTEXTO_NO_RULE = -308,
  IDN2_UNASSIGNED = -309,
  IDN2_BIDI = -310,
  IDN2_DOT_IN_LABEL = -311,
  IDN2_INVALID_TRANSITIONAL = -312,
  IDN2_INVALID_NONTRANSITIONAL = -313,
  IDN2_ALABEL_ROUNDTRIP_FAILED = -314
};

c_pp "extern int idn2_punycode_encode(const uint32_t *, size_t, char *, size_t *) __attribute__((visibility(\"default\")));"
c_proto extern int idn2_punycode_encode(const uint32_t * input, size_t input_length, char * output, size_t * output_length);

c_pp "extern int idn2_punycode_decode(const char *, size_t, uint32_t *, size_t *) __attribute__((visibility(\"default\")));"
c_proto extern int idn2_punycode_decode(const char * input, size_t input_length, uint32_t * output, size_t * output_length);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_pp "extern void free(void *) __attribute__((nothrow));"

c_typedef uint32_t ucs4_t;

c_enum iconv_ilseq_handler { iconveh_error, iconveh_question_mark, iconveh_escape_sequence, iconveh_replacement_character };

c_proto extern const char * locale_charset(void);

c_proto extern uint8_t * u8_strconv_from_encoding(const char * string, const char * fromcode, enum iconv_ilseq_handler handler);

c_proto extern uint8_t * u32_to_u8(const uint32_t * s, size_t n, uint8_t * resultbuf, size_t * lengthp);

c_proto extern int u8_mbtouc_unsafe_aux(ucs4_t * puc, const uint8_t * s, size_t n);

c_fn static inline int u8_mbtouc_unsafe(ucs4_t * puc, const uint8_t * s, size_t n) {
  uint8_t c = *s;
  if (c < 128) {
    *puc = c;
    return 1;
  } else
    return u8_mbtouc_unsafe_aux(puc, s, n);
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

c_proto extern int u8_uctomb_aux(uint8_t * s, ucs4_t uc, ptrdiff_t n);

c_fn static inline int u8_uctomb(uint8_t * s, ucs4_t uc, ptrdiff_t n) {
  if (uc < 128 && n > 0) {
    s[0] = uc;
    return 1;
  } else
    return u8_uctomb_aux(s, uc, n);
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

c_pp "extern size_t u8_strlen(const uint8_t *) __attribute__((pure));"
c_proto extern size_t u8_strlen(const uint8_t * s);

c_enum {
  TEST_NFC = 1,
  TEST_2HYPHEN = 2,
  TEST_HYPHEN_STARTEND = 4,
  TEST_LEADING_COMBINING = 8,
  TEST_DISALLOWED = 16,
  TEST_CONTEXTJ = 32,
  TEST_CONTEXTJ_RULE = 64,
  TEST_CONTEXTO = 128,
  TEST_CONTEXTO_WITH_RULE = 256,
  TEST_CONTEXTO_RULE = 512,
  TEST_UNASSIGNED = 1024,
  TEST_BIDI = 2048,
  TEST_TRANSITIONAL = 4096,
  TEST_NONTRANSITIONAL = 8192,
  TEST_ALLOW_STD3_DISALLOWED = 16384
};

c_proto extern int _idn2_u8_to_u32_nfc(const uint8_t * src, size_t srclen, uint32_t * * out, size_t * outlen, int nfc);

c_pp "extern _Bool _idn2_ascii_p(const uint8_t *, size_t) __attribute__((pure));"
c_proto extern _Bool _idn2_ascii_p(const uint8_t * src, size_t srclen);

c_proto extern int _idn2_label_test(int what, const uint32_t * label, size_t llen);

c_fn int idn2_register_u8(const uint8_t * ulabel, const uint8_t * alabel, uint8_t * * insertname, int flags) {
  int rc;
  if (ulabel == ((void *)0) && alabel == ((void *)0)) {
    if (insertname)
      *insertname = ((void *)0);
    return IDN2_OK;
  }
  if (alabel) {
    size_t alabellen = strlen((char *)alabel);
    size_t u32len = 63 * 4;
    uint32_t u32[1020];
    uint8_t * tmp;
    uint8_t u8[256];
    size_t u8len;
    if (alabellen > 63)
      return IDN2_TOO_BIG_LABEL;
    if (alabellen <= 4)
      return IDN2_INVALID_ALABEL;
    if (alabel[0] != 'x' || alabel[1] != 'n' || alabel[2] != '-' || alabel[3] != '-')
      return IDN2_INVALID_ALABEL;
    if (!_idn2_ascii_p(alabel, alabellen))
      return IDN2_INVALID_ALABEL;
    rc = idn2_punycode_decode((char *)alabel + 4, alabellen - 4, u32, &u32len);
    if (rc != IDN2_OK)
      return rc;
    u8len = (sizeof((u8)));
    if (u32_to_u8(u32, u32len, u8, &u8len) == ((void *)0))
      return IDN2_ENCODING_ERROR;
    u8[u8len] = '\x00';
    if (ulabel) {
      if (strcmp((char *)ulabel, (char *)u8) != 0)
        return IDN2_UALABEL_MISMATCH;
    }
    rc = idn2_register_u8(u8, ((void *)0), &tmp, 0);
    if (rc != IDN2_OK)
      return rc;
    rc = strcmp((char *)alabel, (char *)tmp);
    free(tmp);
    if (rc != 0)
      return IDN2_UALABEL_MISMATCH;
    if (insertname) {
      uint8_t * m = (uint8_t *)strdup((char *)alabel);
      if (!m)
        return IDN2_MALLOC;
      *insertname = m;
    }
  } else {
    size_t ulabellen = u8_strlen(ulabel);
    uint32_t * u32;
    size_t u32len;
    size_t tmpl;
    uint8_t tmp[64];
    if (_idn2_ascii_p(ulabel, ulabellen)) {
      if (ulabellen > 63)
        return IDN2_TOO_BIG_LABEL;
      if (insertname) {
        uint8_t * m = (uint8_t *)strdup((char *)ulabel);
        if (!m)
          return IDN2_MALLOC;
        *insertname = m;
      }
      return IDN2_OK;
    }
    rc = _idn2_u8_to_u32_nfc(ulabel, ulabellen, &u32, &u32len, flags & IDN2_NFC_INPUT);
    if (rc != IDN2_OK)
      return rc;
    rc = _idn2_label_test(TEST_NFC | TEST_DISALLOWED | TEST_UNASSIGNED | TEST_2HYPHEN | TEST_HYPHEN_STARTEND | TEST_LEADING_COMBINING | TEST_CONTEXTJ_RULE | TEST_CONTEXTO_RULE | TEST_BIDI, u32, u32len);
    if (rc != IDN2_OK) {
      free(u32);
      return rc;
    }
    tmp[0] = 'x';
    tmp[1] = 'n';
    tmp[2] = '-';
    tmp[3] = '-';
    tmpl = 63 - 4;
    rc = idn2_punycode_encode(u32, u32len, (char *)tmp + 4, &tmpl);
    free(u32);
    if (rc != IDN2_OK)
      return rc;
    tmp[4 + tmpl] = '\x00';
    if (insertname) {
      uint8_t * m = (uint8_t *)strdup((char *)tmp);
      if (!m)
        return IDN2_MALLOC;
      *insertname = m;
    }
  }
  return IDN2_OK;
}

c_fn int idn2_register_ul(const char * ulabel, const char * alabel, char * * insertname, int flags) {
  uint8_t * utf8ulabel = ((void *)0);
  int rc;
  if (ulabel) {
    const char * encoding = locale_charset();
    utf8ulabel = u8_strconv_from_encoding(ulabel, encoding, iconveh_error);
    if (utf8ulabel == ((void *)0)) {
      if ((*__errno_location()) == 12)
        return IDN2_MALLOC;
      return IDN2_ICONV_FAIL;
    }
  }
  rc = idn2_register_u8(utf8ulabel, (const uint8_t *)alabel, (uint8_t * *)insertname, flags | IDN2_NFC_INPUT);
  free(utf8ulabel);
  return rc;
}

c_tu_end sourceTU

end Libidn2.Lib.Register
