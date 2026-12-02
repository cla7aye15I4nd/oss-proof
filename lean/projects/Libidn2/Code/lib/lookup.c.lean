import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libidn2.Lib.Lookup

open C99

c_tu_begin sourceTU "lib/lookup.c"


c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern char * strcpy(char *restrict, const char *restrict) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern char * strcpy(char * __dest, const char * __src);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern char * strchrnul(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchrnul(const char * __s, int __c);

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

c_pp "extern int idn2_lookup_u8(const uint8_t *, uint8_t **, int) __attribute__((visibility(\"default\")));"
c_proto extern int idn2_lookup_u8(const uint8_t * src, uint8_t * * lookupname, int flags);

c_pp "extern int idn2_lookup_ul(const char *, char **, int) __attribute__((visibility(\"default\")));"
c_proto extern int idn2_lookup_ul(const char * src, char * * lookupname, int flags);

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

c_pp "extern int idn2_to_ascii_4i(const uint32_t *, size_t, char *, int) __attribute__((visibility(\"default\")));"
c_proto extern int idn2_to_ascii_4i(const uint32_t * input, size_t inlen, char * output, int flags);

c_pp "extern int idn2_to_ascii_4i2(const uint32_t *, size_t, char **, int) __attribute__((visibility(\"default\")));"
c_proto extern int idn2_to_ascii_4i2(const uint32_t * input, size_t inlen, char * * output, int flags);

c_pp "extern int idn2_to_ascii_4z(const uint32_t *, char **, int) __attribute__((visibility(\"default\")));"
c_proto extern int idn2_to_ascii_4z(const uint32_t * input, char * * output, int flags);

c_pp "extern int idn2_to_ascii_8z(const char *, char **, int) __attribute__((visibility(\"default\")));"
c_proto extern int idn2_to_ascii_8z(const char * input, char * * output, int flags);

c_pp "extern int idn2_to_ascii_lz(const char *, char **, int) __attribute__((visibility(\"default\")));"
c_proto extern int idn2_to_ascii_lz(const char * input, char * * output, int flags);

c_pp "extern int idn2_punycode_encode(const uint32_t *, size_t, char *, size_t *) __attribute__((visibility(\"default\")));"
c_proto extern int idn2_punycode_encode(const uint32_t * input, size_t input_length, char * output, size_t * output_length);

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

c_fwd struct unicode_normalization_form;

c_typedef const struct unicode_normalization_form * uninorm_t;

c_global extern const struct unicode_normalization_form uninorm_nfc;

c_proto extern uint32_t * u32_normalize(uninorm_t nf, const uint32_t * s, size_t n, uint32_t * resultbuf, size_t * lengthp);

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

c_pp "extern int u32_cmp(const uint32_t *, const uint32_t *, size_t) __attribute__((pure));"
c_proto extern int u32_cmp(const uint32_t * s1, const uint32_t * s2, size_t n);

c_pp "extern size_t u8_strlen(const uint8_t *) __attribute__((pure));"
c_proto extern size_t u8_strlen(const uint8_t * s);

c_pp "extern size_t u32_strlen(const uint32_t *) __attribute__((pure));"
c_proto extern size_t u32_strlen(const uint32_t * s);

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

c_typedef struct {
  uint32_t cp1;
  uint16_t range;
  unsigned int nmappings : 5;
  unsigned int offset : 14;
  unsigned int flag_index : 3;
} IDNAMap;

c_proto int get_idna_map(uint32_t c, IDNAMap * map);

c_proto int get_map_data(uint32_t * dst, const IDNAMap * map);

c_pp "int map_is(const IDNAMap *, unsigned int) __attribute__((pure));"
c_proto int map_is(const IDNAMap * map, unsigned int flags);

c_pp "extern int c_strncasecmp(const char *, const char *, size_t) __attribute__((pure));"
c_proto extern int c_strncasecmp(const char * s1, const char * s2, size_t n);

c_fn static int set_default_flags(int * flags) {
  if (((*flags) & IDN2_TRANSITIONAL) && ((*flags) & IDN2_NONTRANSITIONAL))
    return IDN2_INVALID_FLAGS;
  if (((*flags) & (IDN2_TRANSITIONAL | IDN2_NONTRANSITIONAL)) && ((*flags) & IDN2_NO_TR46))
    return IDN2_INVALID_FLAGS;
  if (((*flags) & IDN2_ALABEL_ROUNDTRIP) && ((*flags) & IDN2_NO_ALABEL_ROUNDTRIP))
    return IDN2_INVALID_FLAGS;
  if (!((*flags) & (IDN2_NO_TR46 | IDN2_TRANSITIONAL)))
    *flags |= IDN2_NONTRANSITIONAL;
  return IDN2_OK;
}

c_fn static int label(const uint8_t * src, size_t srclen, uint8_t * dst, size_t * dstlen, int flags) {
  size_t plen;
  uint32_t * p = ((void *)0);
  const uint8_t * src_org = ((void *)0);
  uint8_t * src_allocated = ((void *)0);
  int rc;
  int check_roundtrip = 0;
  size_t tmpl;
  size_t srclen_org = 0;
  uint32_t label_u32[63];
  size_t label32_len = 63;
  if (_idn2_ascii_p(src, srclen)) {
    if (!(flags & IDN2_NO_ALABEL_ROUNDTRIP) && srclen >= 4 && memcmp(src, "xn--", 4) == 0) {
      rc = idn2_punycode_decode((char *)src + 4, srclen - 4, label_u32, &label32_len);
      if (rc)
        return rc;
      check_roundtrip = 1;
      src_org = src;
      srclen_org = srclen;
      srclen = 63;
      src = src_allocated = u32_to_u8(label_u32, label32_len, ((void *)0), &srclen);
      if (!src) {
        if ((*__errno_location()) == 12)
          return IDN2_MALLOC;
        return IDN2_ENCODING_ERROR;
      }
    } else {
      if (srclen > 63)
        return IDN2_TOO_BIG_LABEL;
      if (srclen > *dstlen)
        return IDN2_TOO_BIG_DOMAIN;
      memcpy(dst, src, srclen);
      *dstlen = srclen;
      return IDN2_OK;
    }
  }
  rc = _idn2_u8_to_u32_nfc(src, srclen, &p, &plen, flags & IDN2_NFC_INPUT);
  if (rc != IDN2_OK)
    goto out;
  if (!(flags & IDN2_TRANSITIONAL)) {
    rc = _idn2_label_test(TEST_NFC | TEST_2HYPHEN | TEST_LEADING_COMBINING | TEST_DISALLOWED | TEST_CONTEXTJ_RULE | TEST_CONTEXTO_WITH_RULE | TEST_UNASSIGNED | TEST_BIDI | ((flags & IDN2_NONTRANSITIONAL) ? TEST_NONTRANSITIONAL : 0) | ((flags & IDN2_USE_STD3_ASCII_RULES) ? 0 : TEST_ALLOW_STD3_DISALLOWED), p, plen);
    if (rc != IDN2_OK)
      goto out;
  }
  dst[0] = 'x';
  dst[1] = 'n';
  dst[2] = '-';
  dst[3] = '-';
  tmpl = *dstlen - 4;
  rc = idn2_punycode_encode(p, plen, (char *)dst + 4, &tmpl);
  if (rc != IDN2_OK)
    goto out;
  *dstlen = 4 + tmpl;
  if (check_roundtrip) {
    if (srclen_org != *dstlen || c_strncasecmp((char *)src_org, (char *)dst, srclen_org)) {
      rc = IDN2_ALABEL_ROUNDTRIP_FAILED;
      goto out;
    }
  } else
    if (!(flags & IDN2_NO_ALABEL_ROUNDTRIP)) {
      rc = idn2_punycode_decode((char *)dst + 4, *dstlen - 4, label_u32, &label32_len);
      if (rc) {
        rc = IDN2_ALABEL_ROUNDTRIP_FAILED;
        goto out;
      }
      if (plen != label32_len || u32_cmp(p, label_u32, label32_len)) {
        rc = IDN2_ALABEL_ROUNDTRIP_FAILED;
        goto out;
      }
    }
  rc = IDN2_OK;
  out:
  free(p);
  free(src_allocated);
  return rc;
}

c_fn static int _tr46(const uint8_t * domain_u8, uint8_t * * out, int flags) {
  size_t len;
  size_t it;
  uint32_t * domain_u32;
  int err = IDN2_OK;
  int rc;
  int transitional = 0;
  int test_flags;
  if (flags & IDN2_TRANSITIONAL)
    transitional = 1;
  if (!(domain_u32 = u8_to_u32(domain_u8, u8_strlen(domain_u8) + 1, ((void *)0), &len))) {
    if ((*__errno_location()) == 12)
      return IDN2_MALLOC;
    return IDN2_ENCODING_ERROR;
  }
  size_t len2 = 0;
  for (it = 0; it < len - 1; it++) {
    IDNAMap map;
    get_idna_map(domain_u32[it], &map);
    if (map_is(&map, 16)) {
      if (domain_u32[it]) {
        free(domain_u32);
        return IDN2_DISALLOWED;
      }
      len2++;
    } else
      if (map_is(&map, 2)) {
        len2 += map.nmappings;
      } else
        if (map_is(&map, 1)) {
          len2++;
        } else
          if (map_is(&map, 4)) {
            continue;
          } else
            if (map_is(&map, 8)) {
              if (transitional) {
                len2 += map.nmappings;
              } else
                len2++;
            } else
              if (!(flags & IDN2_USE_STD3_ASCII_RULES)) {
                if (map_is(&map, 64)) {
                  len2++;
                } else
                  if (map_is(&map, 32)) {
                    len2 += map.nmappings;
                  }
              }
  }
  if (len2 >= 255) {
    free(domain_u32);
    return IDN2_TOO_BIG_DOMAIN;
  }
  uint32_t * tmp = (uint32_t *)malloc((len2 + 1) * (sizeof(uint32_t)));
  if (!tmp) {
    free(domain_u32);
    return IDN2_MALLOC;
  }
  len2 = 0;
  for (it = 0; it < len - 1; it++) {
    uint32_t c = domain_u32[it];
    IDNAMap map;
    get_idna_map(c, &map);
    if (map_is(&map, 16)) {
      tmp[len2++] = c;
    } else
      if (map_is(&map, 2)) {
        len2 += get_map_data(tmp + len2, &map);
      } else
        if (map_is(&map, 1)) {
          tmp[len2++] = c;
        } else
          if (map_is(&map, 4)) {
            continue;
          } else
            if (map_is(&map, 8)) {
              if (transitional) {
                len2 += get_map_data(tmp + len2, &map);
              } else
                tmp[len2++] = c;
            } else
              if (!(flags & IDN2_USE_STD3_ASCII_RULES)) {
                if (map_is(&map, 64)) {
                  tmp[len2++] = c;
                } else
                  if (map_is(&map, 32)) {
                    len2 += get_map_data(tmp + len2, &map);
                  }
              }
  }
  free(domain_u32);
  tmp[len2] = 0;
  domain_u32 = u32_normalize((&uninorm_nfc), tmp, len2 + 1, ((void *)0), &len);
  free(tmp);
  tmp = ((void *)0);
  if (!domain_u32) {
    if ((*__errno_location()) == 12)
      return IDN2_MALLOC;
    return IDN2_ENCODING_ERROR;
  }
  uint32_t * e;
  uint32_t * s;
  for (e = s = domain_u32; *e; s = e) {
    while (*e && *e != '.')
      e++;
    if (e - s >= 4 && s[0] == 'x' && s[1] == 'n' && s[2] == '-' && s[3] == '-') {
      size_t ace_len;
      uint32_t name_u32[63];
      size_t name_len = 63;
      uint8_t * ace;
      ace = u32_to_u8(s + 4, e - s - 4, ((void *)0), &ace_len);
      if (!ace) {
        free(domain_u32);
        if ((*__errno_location()) == 12)
          return IDN2_MALLOC;
        return IDN2_ENCODING_ERROR;
      }
      rc = idn2_punycode_decode((char *)ace, ace_len, name_u32, &name_len);
      free(ace);
      if (rc) {
        free(domain_u32);
        return rc;
      }
      test_flags = (TEST_NFC | TEST_2HYPHEN | TEST_HYPHEN_STARTEND | TEST_LEADING_COMBINING | TEST_NONTRANSITIONAL);
      if (!(flags & IDN2_USE_STD3_ASCII_RULES))
        test_flags |= TEST_ALLOW_STD3_DISALLOWED;
      if ((rc = _idn2_label_test(test_flags, name_u32, name_len)))
        err = rc;
    } else {
      test_flags = transitional ? (TEST_NFC | TEST_2HYPHEN | TEST_HYPHEN_STARTEND | TEST_LEADING_COMBINING | TEST_TRANSITIONAL) : (TEST_NFC | TEST_2HYPHEN | TEST_HYPHEN_STARTEND | TEST_LEADING_COMBINING | TEST_NONTRANSITIONAL);
      if (!(flags & IDN2_USE_STD3_ASCII_RULES))
        test_flags |= TEST_ALLOW_STD3_DISALLOWED;
      if ((rc = _idn2_label_test(test_flags, s, e - s)))
        err = rc;
    }
    if (*e)
      e++;
  }
  if (err == IDN2_OK && out) {
    uint8_t * _out = u32_to_u8(domain_u32, len, ((void *)0), &len);
    free(domain_u32);
    if (!_out) {
      if ((*__errno_location()) == 12)
        return IDN2_MALLOC;
      return IDN2_ENCODING_ERROR;
    }
    *out = _out;
  } else
    free(domain_u32);
  return err;
}

c_fn int idn2_lookup_u8(const uint8_t * src, uint8_t * * lookupname, int flags) {
  size_t lookupnamelen = 0;
  uint8_t _lookupname[256];
  uint8_t * src_allocated = ((void *)0);
  int rc;
  if (src == ((void *)0)) {
    if (lookupname)
      *lookupname = ((void *)0);
    return IDN2_OK;
  }
  rc = set_default_flags(&flags);
  if (rc != IDN2_OK)
    return rc;
  if (!(flags & IDN2_NO_TR46)) {
    uint8_t * out = ((void *)0);
    rc = _tr46(src, &out, flags);
    if (rc != IDN2_OK)
      return rc;
    src = src_allocated = out;
  }
  do {
    const uint8_t * end = (uint8_t *)strchrnul((const char *)src, '.');
    size_t labellen = end - src;
    uint8_t tmp[63];
    size_t tmplen = 63;
    rc = label(src, labellen, tmp, &tmplen, flags);
    if (rc != IDN2_OK) {
      free(src_allocated);
      return rc;
    }
    if (lookupnamelen + tmplen > 255 - (tmplen == 0 && *end == '\x00' ? 1 : 2)) {
      free(src_allocated);
      return IDN2_TOO_BIG_DOMAIN;
    }
    memcpy(_lookupname + lookupnamelen, tmp, tmplen);
    lookupnamelen += tmplen;
    if (*end == '.') {
      if (lookupnamelen + 1 > 255) {
        free(src_allocated);
        return IDN2_TOO_BIG_DOMAIN;
      }
      _lookupname[lookupnamelen] = '.';
      lookupnamelen++;
    }
    _lookupname[lookupnamelen] = '\x00';
    src = end;
  } while (*src++);
  free(src_allocated);
  if (lookupname) {
    uint8_t * tmp = (uint8_t *)malloc(lookupnamelen + 1);
    if (tmp == ((void *)0))
      return IDN2_MALLOC;
    memcpy(tmp, _lookupname, lookupnamelen + 1);
    *lookupname = tmp;
  }
  return IDN2_OK;
}

c_fn int idn2_lookup_ul(const char * src, char * * lookupname, int flags) {
  uint8_t * utf8src = ((void *)0);
  int rc;
  if (src) {
    const char * encoding = locale_charset();
    utf8src = u8_strconv_from_encoding(src, encoding, iconveh_error);
    if (!utf8src) {
      if ((*__errno_location()) == 12)
        return IDN2_MALLOC;
      return IDN2_ICONV_FAIL;
    }
  }
  rc = idn2_lookup_u8(utf8src, (uint8_t * *)lookupname, flags | IDN2_NFC_INPUT);
  free(utf8src);
  return rc;
}

c_fn int idn2_to_ascii_4i(const uint32_t * input, size_t inlen, char * output, int flags) {
  char * out;
  int rc;
  if (!input) {
    if (output)
      *output = 0;
    return IDN2_OK;
  }
  rc = idn2_to_ascii_4i2(input, inlen, &out, flags);
  if (rc == IDN2_OK) {
    size_t len = strlen(out);
    if (len > 63)
      rc = IDN2_TOO_BIG_LABEL;
    else
      if (output)
        strcpy(output, out);
    free(out);
  }
  return rc;
}

c_fn int idn2_to_ascii_4i2(const uint32_t * input, size_t inlen, char * * output, int flags) {
  uint32_t * input_u32;
  uint8_t * input_u8;
  uint8_t * output_u8;
  size_t length;
  int rc;
  if (!input) {
    if (output)
      *output = ((void *)0);
    return IDN2_OK;
  }
  if (inlen >= (size_t)-1 / (sizeof(uint32_t)))
    return IDN2_MALLOC;
  input_u32 = (uint32_t *)malloc((inlen + 1) * (sizeof(uint32_t)));
  if (!input_u32)
    return IDN2_MALLOC;
  u32_cpy(input_u32, input, inlen);
  input_u32[inlen] = 0;
  input_u8 = u32_to_u8(input_u32, inlen + 1, ((void *)0), &length);
  free(input_u32);
  if (!input_u8) {
    if ((*__errno_location()) == 12)
      return IDN2_MALLOC;
    return IDN2_ENCODING_ERROR;
  }
  rc = idn2_lookup_u8(input_u8, &output_u8, flags);
  free(input_u8);
  if (rc == IDN2_OK) {
    if (output)
      *output = (char *)output_u8;
    else
      free(output_u8);
  }
  return rc;
}

c_fn int idn2_to_ascii_4z(const uint32_t * input, char * * output, int flags) {
  uint8_t * input_u8;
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
  rc = idn2_lookup_u8(input_u8, (uint8_t * *)output, flags);
  free(input_u8);
  return rc;
}

c_fn int idn2_to_ascii_8z(const char * input, char * * output, int flags) {
  return idn2_lookup_u8((const uint8_t *)input, (uint8_t * *)output, flags);
}

c_fn int idn2_to_ascii_lz(const char * input, char * * output, int flags) {
  return idn2_lookup_ul(input, output, flags);
}

c_tu_end sourceTU

end Libidn2.Lib.Lookup
