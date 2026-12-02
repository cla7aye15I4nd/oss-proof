import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libidn2.Lib.Idna

open C99

c_tu_begin sourceTU "lib/idna.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_typedef long ptrdiff_t;

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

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

c_pp "int _idn2_bidi(const uint32_t *, size_t) __attribute__((pure));"
c_proto int _idn2_bidi(const uint32_t * label, size_t llen);

c_pp "int _idn2_disallowed_p(uint32_t) __attribute__((const));"
c_proto int _idn2_disallowed_p(uint32_t cp);

c_pp "int _idn2_contextj_p(uint32_t) __attribute__((const));"
c_proto int _idn2_contextj_p(uint32_t cp);

c_pp "int _idn2_contexto_p(uint32_t) __attribute__((const));"
c_proto int _idn2_contexto_p(uint32_t cp);

c_pp "int _idn2_unassigned_p(uint32_t) __attribute__((const));"
c_proto int _idn2_unassigned_p(uint32_t cp);

c_pp "int _idn2_contextj_rule(const uint32_t *, size_t, size_t) __attribute__((pure));"
c_proto int _idn2_contextj_rule(const uint32_t * label, size_t llen, size_t pos);

c_pp "int _idn2_contexto_rule(const uint32_t *, size_t, size_t) __attribute__((pure));"
c_proto int _idn2_contexto_rule(const uint32_t * label, size_t llen, size_t pos);

c_pp "_Bool _idn2_contexto_with_rule(uint32_t) __attribute__((const));"
c_proto _Bool _idn2_contexto_with_rule(uint32_t cp);

c_typedef struct {
  uint32_t cp1;
  uint16_t range;
  unsigned int nmappings : 5;
  unsigned int offset : 14;
  unsigned int flag_index : 3;
} IDNAMap;

c_typedef struct {
  uint32_t cp1;
  uint32_t cp2;
  char check;
} NFCQCMap;

c_proto int get_idna_map(uint32_t c, IDNAMap * map);

c_pp "int map_is(const IDNAMap *, unsigned int) __attribute__((pure));"
c_proto int map_is(const IDNAMap * map, unsigned int flags);

c_pp "NFCQCMap * get_nfcqc_map(uint32_t) __attribute__((pure));"
c_proto NFCQCMap * get_nfcqc_map(uint32_t c);

c_typedef uint32_t ucs4_t;

c_typedef struct {
  uint32_t bitmask : 31;
  unsigned int generic : 1;
  union {
    const void * table;
    _Bool (*lookup_fn)(ucs4_t, uint32_t);
  } lookup;
} uc_general_category_t;

c_global extern const uc_general_category_t UC_CATEGORY_M;

c_pp "extern _Bool uc_is_general_category(ucs4_t, uc_general_category_t) __attribute__((pure));"
c_proto extern _Bool uc_is_general_category(ucs4_t uc, uc_general_category_t category);

c_pp "extern int uc_combining_class(ucs4_t) __attribute__((const));"
c_proto extern int uc_combining_class(ucs4_t uc);

c_fwd struct unicode_normalization_form;

c_typedef const struct unicode_normalization_form * uninorm_t;

c_global extern const struct unicode_normalization_form uninorm_nfc;

c_proto extern uint32_t * u32_normalize(uninorm_t nf, const uint32_t * s, size_t n, uint32_t * resultbuf, size_t * lengthp);

c_proto extern uint32_t * u8_to_u32(const uint8_t * s, size_t n, uint32_t * resultbuf, size_t * lengthp);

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

c_pp "static int _isNFC(uint32_t *, size_t) __attribute__((pure));"
c_fn static int _isNFC(uint32_t * label, size_t len) {
  int lastCanonicalClass = 0;
  int result = 1;
  size_t it;
  for (it = 0; it < len; it++) {
    uint32_t ch = label[it];
    if (ch >= 65536)
      it++;
    int canonicalClass = uc_combining_class(ch);
    if (lastCanonicalClass > canonicalClass && canonicalClass != 0)
      return 0;
    NFCQCMap * map = get_nfcqc_map(ch);
    if (map) {
      if (map->check)
        return 0;
      result = -1;
    }
    lastCanonicalClass = canonicalClass;
  }
  return result;
}

c_fn int _idn2_u8_to_u32_nfc(const uint8_t * src, size_t srclen, uint32_t * * out, size_t * outlen, int nfc) {
  uint32_t * p;
  size_t plen;
  p = u8_to_u32(src, srclen, ((void *)0), &plen);
  if (p == ((void *)0)) {
    if ((*__errno_location()) == 12)
      return IDN2_MALLOC;
    return IDN2_ENCODING_ERROR;
  }
  if (nfc && !_isNFC(p, plen)) {
    size_t tmplen;
    uint32_t * tmp = u32_normalize((&uninorm_nfc), p, plen, ((void *)0), &tmplen);
    free(p);
    if (tmp == ((void *)0)) {
      if ((*__errno_location()) == 12)
        return IDN2_MALLOC;
      return IDN2_NFC;
    }
    p = tmp;
    plen = tmplen;
  }
  *out = p;
  *outlen = plen;
  return IDN2_OK;
}

c_fn _Bool _idn2_ascii_p(const uint8_t * src, size_t srclen) {
  size_t i;
  for (i = 0; i < srclen; i++)
    if (src[i] >= 128)
      return 0;
  return 1;
}

c_fn int _idn2_label_test(int what, const uint32_t * label, size_t llen) {
  if (what & TEST_NFC) {
    size_t plen;
    uint32_t * p = u32_normalize((&uninorm_nfc), label, llen, ((void *)0), &plen);
    int ok;
    if (p == ((void *)0)) {
      if ((*__errno_location()) == 12)
        return IDN2_MALLOC;
      return IDN2_NFC;
    }
    ok = llen == plen && memcmp(label, p, plen * (sizeof((*label)))) == 0;
    free(p);
    if (!ok)
      return IDN2_NOT_NFC;
  }
  if (what & TEST_2HYPHEN) {
    if (llen >= 4 && label[2] == '-' && label[3] == '-')
      return IDN2_2HYPHEN;
  }
  if (what & TEST_HYPHEN_STARTEND) {
    if (llen > 0 && (label[0] == '-' || label[llen - 1] == '-'))
      return IDN2_HYPHEN_STARTEND;
  }
  if (what & TEST_LEADING_COMBINING) {
    if (llen > 0 && uc_is_general_category(label[0], UC_CATEGORY_M))
      return IDN2_LEADING_COMBINING;
  }
  if (what & TEST_DISALLOWED) {
    size_t i;
    for (i = 0; i < llen; i++)
      if (_idn2_disallowed_p(label[i])) {
        if ((what & (TEST_TRANSITIONAL | TEST_NONTRANSITIONAL)) && (what & TEST_ALLOW_STD3_DISALLOWED)) {
          IDNAMap map;
          get_idna_map(label[i], &map);
          if (map_is(&map, 64) || map_is(&map, 32))
            continue;
        }
        return IDN2_DISALLOWED;
      }
  }
  if (what & TEST_CONTEXTJ) {
    size_t i;
    for (i = 0; i < llen; i++)
      if (_idn2_contextj_p(label[i]))
        return IDN2_CONTEXTJ;
  }
  if (what & TEST_CONTEXTJ_RULE) {
    size_t i;
    int rc;
    for (i = 0; i < llen; i++) {
      rc = _idn2_contextj_rule(label, llen, i);
      if (rc != IDN2_OK)
        return rc;
    }
  }
  if (what & TEST_CONTEXTO) {
    size_t i;
    for (i = 0; i < llen; i++)
      if (_idn2_contexto_p(label[i]))
        return IDN2_CONTEXTO;
  }
  if (what & TEST_CONTEXTO_WITH_RULE) {
    size_t i;
    for (i = 0; i < llen; i++)
      if (_idn2_contexto_p(label[i]) && !_idn2_contexto_with_rule(label[i]))
        return IDN2_CONTEXTO_NO_RULE;
  }
  if (what & TEST_CONTEXTO_RULE) {
    size_t i;
    int rc;
    for (i = 0; i < llen; i++) {
      rc = _idn2_contexto_rule(label, llen, i);
      if (rc != IDN2_OK)
        return rc;
    }
  }
  if (what & TEST_UNASSIGNED) {
    size_t i;
    for (i = 0; i < llen; i++)
      if (_idn2_unassigned_p(label[i]))
        return IDN2_UNASSIGNED;
  }
  if (what & TEST_BIDI) {
    int rc = _idn2_bidi(label, llen);
    if (rc != IDN2_OK)
      return rc;
  }
  if (what & (TEST_TRANSITIONAL | TEST_NONTRANSITIONAL)) {
    size_t i;
    int transitional = what & TEST_TRANSITIONAL;
    for (i = 0; i < llen; i++)
      if (label[i] == 46)
        return IDN2_DOT_IN_LABEL;
    for (i = 0; i < llen; i++) {
      IDNAMap map;
      get_idna_map(label[i], &map);
      if (map_is(&map, 1) || (!transitional && map_is(&map, 8)))
        continue;
      if (what & TEST_ALLOW_STD3_DISALLOWED && (map_is(&map, 64) || map_is(&map, 32)))
        continue;
      return transitional ? IDN2_INVALID_TRANSITIONAL : IDN2_INVALID_NONTRANSITIONAL;
    }
  }
  return IDN2_OK;
}

c_tu_end sourceTU

end Libidn2.Lib.Idna
