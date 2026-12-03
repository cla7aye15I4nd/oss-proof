import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libidn2.Lib.Decode

open C99

c_tu_begin sourceTU "lib/decode.c"


c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

c_typedef unsigned long size_t;

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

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

c_pp "extern int idn2_to_unicode_8z4z(const char *, uint32_t **, int) __attribute__((visibility(\"default\")));"
c_proto extern int idn2_to_unicode_8z4z(const char * input, uint32_t * * output, int flags);

c_pp "extern int idn2_to_unicode_4z4z(const uint32_t *, uint32_t **, int) __attribute__((visibility(\"default\")));"
c_proto extern int idn2_to_unicode_4z4z(const uint32_t * input, uint32_t * * output, int flags);

c_pp "extern int idn2_to_unicode_44i(const uint32_t *, size_t, uint32_t *, size_t *, int) __attribute__((visibility(\"default\")));"
c_proto extern int idn2_to_unicode_44i(const uint32_t * in, size_t inlen, uint32_t * out, size_t * outlen, int flags);

c_pp "extern int idn2_to_unicode_8z8z(const char *, char **, int) __attribute__((visibility(\"default\")));"
c_proto extern int idn2_to_unicode_8z8z(const char * input, char * * output, int flags);

c_pp "extern int idn2_to_unicode_8zlz(const char *, char **, int) __attribute__((visibility(\"default\")));"
c_proto extern int idn2_to_unicode_8zlz(const char * input, char * * output, int flags);

c_pp "extern int idn2_to_unicode_lzlz(const char *, char **, int) __attribute__((visibility(\"default\")));"
c_proto extern int idn2_to_unicode_lzlz(const char * input, char * * output, int flags);

c_pp "extern int idn2_punycode_decode(const char *, size_t, uint32_t *, size_t *) __attribute__((visibility(\"default\")));"
c_proto extern int idn2_punycode_decode(const char * input, size_t input_length, uint32_t * output, size_t * output_length);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"

c_typedef uint32_t ucs4_t;

c_enum iconv_ilseq_handler { iconveh_error, iconveh_question_mark, iconveh_escape_sequence, iconveh_replacement_character };

c_proto extern const char * locale_charset(void);

c_proto extern uint8_t * u8_strconv_from_encoding(const char * string, const char * fromcode, enum iconv_ilseq_handler handler);

c_proto extern char * u8_strconv_to_encoding(const uint8_t * string, const char * tocode, enum iconv_ilseq_handler handler);

c_proto extern uint32_t * u8_to_u32(const uint8_t * s, size_t n, uint32_t * resultbuf, size_t * lengthp);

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

c_proto extern uint32_t * u32_cpy(uint32_t * dest, const uint32_t * src, size_t n);

c_proto extern uint32_t * u32_cpy_alloc(const uint32_t * s, size_t n);

c_pp "extern size_t u32_strlen(const uint32_t *) __attribute__((pure));"
c_proto extern size_t u32_strlen(const uint32_t * s);

c_fn int idn2_to_unicode_8z4z(const char * input, uint32_t * * output, int flags) {
  (void)flags;
  uint32_t * domain_u32;
  int rc;
  if (!input) {
    if (output)
      *output = ((void *)0);
    return IDN2_OK;
  }
  uint32_t out_u32[256];
  size_t out_len = 0;
  const char * e;
  const char * s;
  for (e = s = input; *e; s = e) {
    uint32_t label_u32[63];
    size_t label_len = 63;
    while (*e && *e != '.')
      e++;
    if (e - s >= 4 && (s[0] == 'x' || s[0] == 'X') && (s[1] == 'n' || s[1] == 'N') && s[2] == '-' && s[3] == '-') {
      s += 4;
      rc = idn2_punycode_decode((char *)s, e - s, label_u32, &label_len);
      if (rc)
        return rc;
      if (out_len + label_len + (*e == '.') > 255)
        return IDN2_TOO_BIG_DOMAIN;
      u32_cpy(out_u32 + out_len, label_u32, label_len);
    } else {
      if (!(domain_u32 = u8_to_u32((uint8_t *)s, e - s, ((void *)0), &label_len))) {
        if ((*__errno_location()) == 12)
          return IDN2_MALLOC;
        return IDN2_ENCODING_ERROR;
      }
      if (label_len > 63) {
        free(domain_u32);
        return IDN2_TOO_BIG_LABEL;
      }
      if (out_len + label_len + (*e == '.') > 255) {
        free(domain_u32);
        return IDN2_TOO_BIG_DOMAIN;
      }
      u32_cpy(out_u32 + out_len, domain_u32, label_len);
      free(domain_u32);
    }
    out_len += label_len;
    if (*e) {
      out_u32[out_len++] = '.';
      e++;
    }
  }
  if (output) {
    uint32_t * _out;
    out_u32[out_len] = 0;
    _out = u32_cpy_alloc(out_u32, out_len + 1);
    if (!_out) {
      if ((*__errno_location()) == 12)
        return IDN2_MALLOC;
      return IDN2_ENCODING_ERROR;
    }
    *output = _out;
  }
  return IDN2_OK;
}

c_fn int idn2_to_unicode_4z4z(const uint32_t * input, uint32_t * * output, int flags) {
  uint8_t * input_u8;
  uint32_t * output_u32;
  size_t length;
  int rc;
  if (!input) {
    if (output)
      *output = ((void *)0);
    return IDN2_OK;
  }
  input_u8 = u32_to_u8(input, u32_strlen(input) + 1, ((void *)0), &length);
  if (!input_u8) {
    if ((*__errno_location()) == 12)
      return IDN2_MALLOC;
    return IDN2_ENCODING_ERROR;
  }
  rc = idn2_to_unicode_8z4z((char *)input_u8, &output_u32, flags);
  free(input_u8);
  if (rc == IDN2_OK) {
    if (output)
      *output = output_u32;
    else
      free(output_u32);
  }
  return rc;
}

c_fn int idn2_to_unicode_44i(const uint32_t * in, size_t inlen, uint32_t * out, size_t * outlen, int flags) {
  uint32_t * input_u32;
  uint32_t * output_u32;
  size_t len;
  int rc;
  if (!in) {
    if (outlen)
      *outlen = 0;
    return IDN2_OK;
  }
  if (inlen >= (size_t)-1 / (sizeof(uint32_t)))
    return IDN2_MALLOC;
  input_u32 = (uint32_t *)malloc((inlen + 1) * (sizeof(uint32_t)));
  if (!input_u32)
    return IDN2_MALLOC;
  u32_cpy(input_u32, in, inlen);
  input_u32[inlen] = 0;
  rc = idn2_to_unicode_4z4z(input_u32, &output_u32, flags);
  free(input_u32);
  if (rc != IDN2_OK)
    return rc;
  len = u32_strlen(output_u32);
  if (out && outlen)
    u32_cpy(out, output_u32, len < *outlen ? len : *outlen);
  free(output_u32);
  if (outlen)
    *outlen = len;
  return IDN2_OK;
}

c_fn int idn2_to_unicode_8z8z(const char * input, char * * output, int flags) {
  uint32_t * output_u32;
  uint8_t * output_u8;
  size_t length;
  int rc;
  if (!input) {
    if (output)
      *output = ((void *)0);
    return IDN2_OK;
  }
  rc = idn2_to_unicode_8z4z(input, &output_u32, flags);
  if (rc != IDN2_OK)
    return rc;
  output_u8 = u32_to_u8(output_u32, u32_strlen(output_u32) + 1, ((void *)0), &length);
  free(output_u32);
  if (!output_u8) {
    if ((*__errno_location()) == 12)
      return IDN2_MALLOC;
    return IDN2_ENCODING_ERROR;
  }
  if (output)
    *output = (char *)output_u8;
  else
    free(output_u8);
  return IDN2_OK;
}

c_fn int idn2_to_unicode_8zlz(const char * input, char * * output, int flags) {
  int rc;
  uint8_t * output_u8;
  uint8_t * output_l8;
  const char * encoding;
  if (!input) {
    if (output)
      *output = ((void *)0);
    return IDN2_OK;
  }
  rc = idn2_to_unicode_8z8z(input, (char * *)&output_u8, flags);
  if (rc != IDN2_OK)
    return rc;
  encoding = locale_charset();
  output_l8 = (uint8_t *)u8_strconv_to_encoding(output_u8, encoding, iconveh_error);
  if (!output_l8) {
    if ((*__errno_location()) == 12)
      rc = IDN2_MALLOC;
    else
      rc = IDN2_ENCODING_ERROR;
    free(output_l8);
  } else {
    if (output)
      *output = (char *)output_l8;
    else
      free(output_l8);
    rc = IDN2_OK;
  }
  free(output_u8);
  return rc;
}

c_fn int idn2_to_unicode_lzlz(const char * input, char * * output, int flags) {
  uint8_t * input_l8;
  const char * encoding;
  int rc;
  if (!input) {
    if (output)
      *output = ((void *)0);
    return IDN2_OK;
  }
  encoding = locale_charset();
  input_l8 = u8_strconv_from_encoding(input, encoding, iconveh_error);
  if (!input_l8) {
    if ((*__errno_location()) == 12)
      return IDN2_MALLOC;
    return IDN2_ICONV_FAIL;
  }
  rc = idn2_to_unicode_8zlz((char *)input_l8, output, flags);
  free(input_l8);
  return rc;
}

c_tu_end sourceTU

end Libidn2.Lib.Decode
