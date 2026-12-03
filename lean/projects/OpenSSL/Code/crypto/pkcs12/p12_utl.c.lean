import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoPkcs12.P12Utl

open C99

c_tu_begin sourceTU "crypto/pkcs12/p12_utl.c"


c_typedef unsigned long size_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_fwd struct _IO_FILE;

c_typedef struct _IO_FILE FILE;

c_fwd struct _IO_marker;

c_fwd struct _IO_codecvt;

c_fwd struct _IO_wide_data;

c_typedef void _IO_lock_t;

c_struct _IO_FILE {
  int _flags;
  char * _IO_read_ptr;
  char * _IO_read_end;
  char * _IO_read_base;
  char * _IO_write_base;
  char * _IO_write_ptr;
  char * _IO_write_end;
  char * _IO_buf_base;
  char * _IO_buf_end;
  char * _IO_save_base;
  char * _IO_backup_base;
  char * _IO_save_end;
  struct _IO_marker * _markers;
  struct _IO_FILE * _chain;
  int _fileno;
  int _flags2 : 24;
  char _short_backupbuf[1];
  __off_t _old_offset;
  unsigned short _cur_column;
  signed char _vtable_offset;
  char _shortbuf[1];
  _IO_lock_t * _lock;
  __off64_t _offset;
  struct _IO_codecvt * _codecvt;
  struct _IO_wide_data * _wide_data;
  struct _IO_FILE * _freeres_list;
  void * _freeres_buf;
  struct _IO_FILE * * _prevchain;
  int _mode;
  int _unused3;
  __uint64_t _total_written;
  char _unused2[8];
};

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_typedef __uint32_t uint32_t;

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_INTEGER;

c_typedef struct asn1_string_st ASN1_ENUMERATED;

c_typedef struct asn1_string_st ASN1_BIT_STRING;

c_typedef struct asn1_string_st ASN1_OCTET_STRING;

c_typedef struct asn1_string_st ASN1_PRINTABLESTRING;

c_typedef struct asn1_string_st ASN1_T61STRING;

c_typedef struct asn1_string_st ASN1_IA5STRING;

c_typedef struct asn1_string_st ASN1_GENERALSTRING;

c_typedef struct asn1_string_st ASN1_UNIVERSALSTRING;

c_typedef struct asn1_string_st ASN1_BMPSTRING;

c_typedef struct asn1_string_st ASN1_UTCTIME;

c_typedef struct asn1_string_st ASN1_GENERALIZEDTIME;

c_typedef struct asn1_string_st ASN1_VISIBLESTRING;

c_typedef struct asn1_string_st ASN1_UTF8STRING;

c_typedef struct asn1_string_st ASN1_STRING;

c_typedef int ASN1_BOOLEAN;

c_fwd struct asn1_type_st;

c_typedef struct asn1_type_st ASN1_TYPE;

c_fwd struct asn1_object_st;

c_typedef struct asn1_object_st ASN1_OBJECT;

c_fwd struct ASN1_ITEM_st;

c_typedef struct ASN1_ITEM_st ASN1_ITEM;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_fwd struct stack_st_X509_ALGOR;

c_fwd struct ASN1_VALUE_st;

c_typedef struct ASN1_VALUE_st ASN1_VALUE;

c_struct asn1_type_st {
  int type;
  union {
    char * ptr;
    ASN1_BOOLEAN boolean;
    ASN1_STRING * asn1_string;
    ASN1_OBJECT * object;
    ASN1_INTEGER * integer;
    ASN1_ENUMERATED * enumerated;
    ASN1_BIT_STRING * bit_string;
    ASN1_OCTET_STRING * octet_string;
    ASN1_PRINTABLESTRING * printablestring;
    ASN1_T61STRING * t61string;
    ASN1_IA5STRING * ia5string;
    ASN1_GENERALSTRING * generalstring;
    ASN1_BMPSTRING * bmpstring;
    ASN1_UNIVERSALSTRING * universalstring;
    ASN1_UTCTIME * utctime;
    ASN1_GENERALIZEDTIME * generalizedtime;
    ASN1_VISIBLESTRING * visiblestring;
    ASN1_UTF8STRING * utf8string;
    ASN1_STRING * set;
    ASN1_STRING * sequence;
    ASN1_VALUE * asn1_value;
  } value;
};

c_proto void * ASN1_item_d2i_fp_ex(const ASN1_ITEM * it, FILE * in, void * x, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int ASN1_item_i2d_fp(const ASN1_ITEM * it, FILE * out, const void * x);

c_proto void * ASN1_item_d2i_bio_ex(const ASN1_ITEM * it, BIO * in, void * pval, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int ASN1_item_i2d_bio(const ASN1_ITEM * it, BIO * out, const void * x);

c_fwd struct stack_st_X509;

c_fwd struct stack_st_X509_CRL;

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_fwd struct X509_sig_st;

c_typedef struct X509_sig_st X509_SIG;

c_struct PKCS7_CTX_st {
  OSSL_LIB_CTX * libctx;
  char * propq;
};

c_typedef struct PKCS7_CTX_st PKCS7_CTX;

c_fwd struct stack_st_PKCS7_SIGNER_INFO;

c_fwd struct stack_st_PKCS7_RECIP_INFO;

c_fwd struct pkcs7_st;

c_struct pkcs7_signed_st {
  ASN1_INTEGER * version;
  struct stack_st_X509_ALGOR * md_algs;
  struct stack_st_X509 * cert;
  struct stack_st_X509_CRL * crl;
  struct stack_st_PKCS7_SIGNER_INFO * signer_info;
  struct pkcs7_st * contents;
};

c_typedef struct pkcs7_signed_st PKCS7_SIGNED;

c_struct pkcs7_enc_content_st {
  ASN1_OBJECT * content_type;
  X509_ALGOR * algorithm;
  ASN1_OCTET_STRING * enc_data;
  const EVP_CIPHER * cipher;
  const PKCS7_CTX * ctx;
};

c_typedef struct pkcs7_enc_content_st PKCS7_ENC_CONTENT;

c_struct pkcs7_enveloped_st {
  ASN1_INTEGER * version;
  struct stack_st_PKCS7_RECIP_INFO * recipientinfo;
  PKCS7_ENC_CONTENT * enc_data;
};

c_typedef struct pkcs7_enveloped_st PKCS7_ENVELOPE;

c_struct pkcs7_signedandenveloped_st {
  ASN1_INTEGER * version;
  struct stack_st_X509_ALGOR * md_algs;
  struct stack_st_X509 * cert;
  struct stack_st_X509_CRL * crl;
  struct stack_st_PKCS7_SIGNER_INFO * signer_info;
  PKCS7_ENC_CONTENT * enc_data;
  struct stack_st_PKCS7_RECIP_INFO * recipientinfo;
};

c_typedef struct pkcs7_signedandenveloped_st PKCS7_SIGN_ENVELOPE;

c_struct pkcs7_digest_st {
  ASN1_INTEGER * version;
  X509_ALGOR * md;
  struct pkcs7_st * contents;
  ASN1_OCTET_STRING * digest;
};

c_typedef struct pkcs7_digest_st PKCS7_DIGEST;

c_struct pkcs7_encrypted_st {
  ASN1_INTEGER * version;
  PKCS7_ENC_CONTENT * enc_data;
};

c_typedef struct pkcs7_encrypted_st PKCS7_ENCRYPT;

c_struct pkcs7_st {
  unsigned char * asn1;
  long length;
  int state;
  int detached;
  ASN1_OBJECT * type;
  union {
    char * ptr;
    ASN1_OCTET_STRING * data;
    PKCS7_SIGNED * sign;
    PKCS7_ENVELOPE * enveloped;
    PKCS7_SIGN_ENVELOPE * signed_and_enveloped;
    PKCS7_DIGEST * digest;
    PKCS7_ENCRYPT * encrypted;
    ASN1_TYPE * other;
  } d;
  PKCS7_CTX ctx;
};

c_typedef struct pkcs7_st PKCS7;

c_fwd struct PKCS12_MAC_DATA_st;

c_typedef struct PKCS12_MAC_DATA_st PKCS12_MAC_DATA;

c_fwd struct PKCS12_st;

c_typedef struct PKCS12_st PKCS12;

c_proto unsigned char * OPENSSL_asc2uni(const char * asc, int asclen, unsigned char * * uni, int * unilen);

c_proto char * OPENSSL_uni2asc(const unsigned char * uni, int unilen);

c_proto extern const ASN1_ITEM * PKCS12_it(void);

c_struct PKCS12_MAC_DATA_st {
  X509_SIG * dinfo;
  ASN1_OCTET_STRING * salt;
  ASN1_INTEGER * iter;
};

c_struct PKCS12_st {
  ASN1_INTEGER * version;
  PKCS12_MAC_DATA * mac;
  PKCS7 * authsafes;
};

c_proto const PKCS7_CTX * ossl_pkcs12_get0_pkcs7ctx(const PKCS12 * p12);

c_proto OSSL_LIB_CTX * ossl_pkcs7_ctx_get0_libctx(const PKCS7_CTX * ctx);

c_proto const char * ossl_pkcs7_ctx_get0_propq(const PKCS7_CTX * ctx);

c_struct asn1_string_st {
  int length;
  int type;
  unsigned char * data;
  long flags;
};

c_struct asn1_object_st {
  const char * sn;
  const char * ln;
  int nid;
  int length;
  const unsigned char * data;
  int flags;
};

c_proto int ossl_utf8_getc_internal(const unsigned char * str, int len, uint32_t * val);

c_proto int ossl_utf8_putc_internal(unsigned char * str, int len, uint32_t value);

c_pp "__attribute__((unused))"
c_fn static inline int safe_add_int(int a, int b, int * err) {
  int r;
  if (!__builtin_add_overflow(a, b, &r))
    return r;
  *err |= 1;
  return a < 0 ? (-((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1)) - 1) : ((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1));
}

c_pp "__attribute__((unused))"
c_fn static inline int safe_sub_int(int a, int b, int * err) {
  int r;
  if (!__builtin_sub_overflow(a, b, &r))
    return r;
  *err |= 1;
  return a < 0 ? (-((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1)) - 1) : ((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1));
}

c_pp "__attribute__((unused))"
c_fn static inline int safe_mul_int(int a, int b, int * err) {
  int r;
  if (!__builtin_mul_overflow(a, b, &r))
    return r;
  *err |= 1;
  return (a < 0) ^ (b < 0) ? (-((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1)) - 1) : ((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1));
}

c_pp "__attribute__((unused))"
c_fn static inline int safe_div_int(int a, int b, int * err) {
  if (b == 0) {
    *err |= 1;
    return a < 0 ? (-((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1)) - 1) : ((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1));
  }
  if (b == -1 && a == (-((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1)) - 1)) {
    *err |= 1;
    return ((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1));
  }
  return a / b;
}

c_pp "__attribute__((unused))"
c_fn static inline int safe_mod_int(int a, int b, int * err) {
  if (b == 0) {
    *err |= 1;
    return 0;
  }
  if (b == -1 && a == (-((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1)) - 1)) {
    *err |= 1;
    return ((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1));
  }
  return a % b;
}

c_pp "__attribute__((unused))"
c_fn static inline int safe_div_round_up_int(int a, int b, int * errp) {
  int x;
  int * err;
  int err_local = 0;
  err = errp != ((void *)0) ? errp : &err_local;
  if (b > 0 && a > 0) {
    if (a < ((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1)) - b)
      return (a + b - 1) / b;
    return a / b + (a % b != 0);
  }
  if (b == 0) {
    *err |= 1;
    return a == 0 ? 0 : ((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1));
  }
  if (a == 0)
    return 0;
  x = safe_mod_int(a, b, err);
  return safe_add_int(safe_div_int(a, b, err), x != 0, err);
}

c_pp "__attribute__((unused))"
c_fn static inline int safe_neg_int(int a, int * err) {
  if (a != (-((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1)) - 1))
    return -a;
  *err |= 1;
  return (-((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1)) - 1);
}

c_pp "__attribute__((unused))"
c_fn static inline int safe_muldiv_int(int a, int b, int c, int * err) {
  int e2 = 0;
  int negative;
  int q;
  int r;
  int x;
  int y;
  if (c == 0) {
    *err |= 1;
    return a == 0 || b == 0 ? 0 : ((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1));
  }
  x = safe_mul_int(a, b, &e2);
  if (!e2)
    return safe_div_int(x, c, err);
  negative = (a < 0) ^ (b < 0) ^ (c < 0);
  if (a > 0)
    a = -a;
  if (b > 0)
    b = -b;
  if (c > 0)
    c = -c;
  x = c == -1 ? a : -(a / c);
  y = c == -1 ? 0 : a % c;
  q = r = 0;
  e2 = 0;
  while (b != 0) {
    if (b % 2 != 0) {
      q = safe_add_int(q, x, &e2);
      if (r <= c - y) {
        r -= c - y;
        q = safe_add_int(q, -1, &e2);
      } else {
        r += y;
      }
      if (e2)
        goto overflow;
    }
    b /= 2;
    if (b == 0)
      break;
    x = safe_add_int(x, x, &e2);
    if (y <= c - y) {
      y -= c - y;
      x = safe_add_int(x, -1, &e2);
    } else {
      y += y;
    }
    if (e2)
      goto overflow;
  }
  return negative ? q : safe_neg_int(q, err);
  overflow:
  *err |= 1;
  return negative ? (-((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1)) - 1) : ((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1));
}

c_pp "__attribute__((unused))"
c_fn static inline int safe_abs_int(int a, int * err) {
  if (a != (-((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1)) - 1))
    return a < 0 ? -a : a;
  *err |= 1;
  return (-((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1)) - 1);
}

c_fn unsigned char * OPENSSL_asc2uni(const char * asc, int asclen, unsigned char * * uni, int * unilen) {
  int ulen;
  int i;
  int err = 0;
  unsigned char * unitmp;
  if (asc == ((void *)0)) {
    if (asclen != 0)
      return ((void *)0);
  } else
    if (asclen == -1) {
      size_t len = strlen(asc);
      if (len > 2147483647)
        return ((void *)0);
      asclen = (int)len;
    }
  if (asclen < 0)
    return ((void *)0);
  ulen = safe_add_int(safe_mul_int(asclen, 2, &err), 2, &err);
  if (err)
    return ((void *)0);
  if ((unitmp = CRYPTO_malloc(ulen, "crypto/pkcs12/p12_utl.c", 45)) == ((void *)0))
    return ((void *)0);
  for (i = 0; i < ulen - 2; i += 2) {
    unitmp[i] = 0;
    unitmp[i + 1] = asc[i >> 1];
  }
  unitmp[ulen - 2] = 0;
  unitmp[ulen - 1] = 0;
  if (unilen)
    *unilen = ulen;
  if (uni)
    *uni = unitmp;
  return unitmp;
}

c_fn char * OPENSSL_uni2asc(const unsigned char * uni, int unilen) {
  int asclen;
  int i;
  char * asctmp;
  if (unilen & 1)
    return ((void *)0);
  if (unilen < 0)
    return ((void *)0);
  asclen = unilen / 2;
  if (!unilen || uni[unilen - 1])
    asclen++;
  if ((asctmp = CRYPTO_malloc(asclen, "crypto/pkcs12/p12_utl.c", 75)) == ((void *)0))
    return ((void *)0);
  for (i = 0; i < unilen; i += 2)
    asctmp[i >> 1] = uni[i + 1];
  asctmp[asclen - 1] = 0;
  return asctmp;
}

c_fn unsigned char * OPENSSL_utf82uni(const char * asc, int asclen, unsigned char * * uni, int * unilen) {
  int ulen;
  int i;
  int j;
  unsigned char * unitmp;
  unsigned char * ret;
  uint32_t utf32chr = 0;
  if (asc == ((void *)0)) {
    if (asclen != 0)
      return ((void *)0);
  } else
    if (asclen == -1) {
      size_t len = strlen(asc);
      if (len > 2147483647)
        return ((void *)0);
      asclen = (int)len;
    }
  if (asclen < 0)
    return ((void *)0);
  for (ulen = 0, i = 0; i < asclen; i += j) {
    j = ossl_utf8_getc_internal((const unsigned char *)asc + i, asclen - i, &utf32chr);
    if (j < 0)
      return OPENSSL_asc2uni(asc, asclen, uni, unilen);
    if (utf32chr > 1114111)
      return ((void *)0);
    if (ulen > 2147483647 - 6)
      return ((void *)0);
    if (utf32chr >= 65536)
      ulen += 2 * 2;
    else
      ulen += 2;
  }
  ulen += 2;
  if ((ret = CRYPTO_malloc(ulen, "crypto/pkcs12/p12_utl.c", 153)) == ((void *)0))
    return ((void *)0);
  for (unitmp = ret, i = 0; i < asclen; i += j) {
    j = ossl_utf8_getc_internal((const unsigned char *)asc + i, asclen - i, &utf32chr);
    if (utf32chr >= 65536) {
      unsigned int hi;
      unsigned int lo;
      utf32chr -= 65536;
      hi = 55296 + (utf32chr >> 10);
      lo = 56320 + (utf32chr & 1023);
      *unitmp++ = (unsigned char)(hi >> 8);
      *unitmp++ = (unsigned char)(hi);
      *unitmp++ = (unsigned char)(lo >> 8);
      *unitmp++ = (unsigned char)(lo);
    } else {
      *unitmp++ = (unsigned char)(utf32chr >> 8);
      *unitmp++ = (unsigned char)(utf32chr);
    }
  }
  *unitmp++ = 0;
  *unitmp++ = 0;
  if (unilen)
    *unilen = ulen;
  if (uni)
    *uni = ret;
  return ret;
}

c_fn static int bmp_to_utf8(char * str, const unsigned char * utf16, int len) {
  uint32_t utf32chr;
  if (len == 0)
    return 0;
  if (len < 2)
    return -1;
  utf32chr = (utf16[0] << 8) | utf16[1];
  if (utf32chr >= 55296 && utf32chr < 57344) {
    unsigned int lo;
    if (len < 4)
      return -1;
    utf32chr -= 55296;
    utf32chr <<= 10;
    lo = (utf16[2] << 8) | utf16[3];
    if (lo < 56320 || lo >= 57344)
      return -1;
    utf32chr |= lo - 56320;
    utf32chr += 65536;
  }
  return ossl_utf8_putc_internal((unsigned char *)str, 4, utf32chr);
}

c_fn char * OPENSSL_uni2utf8(const unsigned char * uni, int unilen) {
  int asclen;
  int i;
  int j;
  char * asctmp;
  if (unilen & 1)
    return ((void *)0);
  if (unilen < 0)
    return ((void *)0);
  for (asclen = 0, i = 0; i < unilen; ) {
    j = bmp_to_utf8(((void *)0), uni + i, unilen - i);
    if (j < 0)
      return OPENSSL_uni2asc(uni, unilen);
    if (j == 4)
      i += 4;
    else
      i += 2;
    asclen += j;
  }
  if (!unilen || (uni[unilen - 2] || uni[unilen - 1]))
    asclen++;
  if ((asctmp = CRYPTO_malloc(asclen, "crypto/pkcs12/p12_utl.c", 245)) == ((void *)0))
    return ((void *)0);
  for (asclen = 0, i = 0; i < unilen; ) {
    j = bmp_to_utf8(asctmp + asclen, uni + i, unilen - i);
    if (j < 0) {
      CRYPTO_free(asctmp, "crypto/pkcs12/p12_utl.c", 253);
      return ((void *)0);
    }
    if (j == 4)
      i += 4;
    else
      i += 2;
    asclen += j;
  }
  if (!unilen || (uni[unilen - 2] || uni[unilen - 1]))
    asctmp[asclen] = '\x00';
  return asctmp;
}

c_fn int i2d_PKCS12_bio(BIO * bp, const PKCS12 * p12) {
  return ASN1_item_i2d_bio((PKCS12_it()), bp, p12);
}

c_fn int i2d_PKCS12_fp(FILE * fp, const PKCS12 * p12) {
  return ASN1_item_i2d_fp((PKCS12_it()), fp, p12);
}

c_fn PKCS12 * d2i_PKCS12_bio(BIO * bp, PKCS12 * * p12) {
  OSSL_LIB_CTX * libctx = ((void *)0);
  const char * propq = ((void *)0);
  const PKCS7_CTX * p7ctx = ((void *)0);
  if (p12 != ((void *)0)) {
    p7ctx = ossl_pkcs12_get0_pkcs7ctx(*p12);
    if (p7ctx != ((void *)0)) {
      libctx = ossl_pkcs7_ctx_get0_libctx(p7ctx);
      propq = ossl_pkcs7_ctx_get0_propq(p7ctx);
    }
  }
  return ASN1_item_d2i_bio_ex((PKCS12_it()), bp, p12, libctx, propq);
}

c_fn PKCS12 * d2i_PKCS12_fp(FILE * fp, PKCS12 * * p12) {
  OSSL_LIB_CTX * libctx = ((void *)0);
  const char * propq = ((void *)0);
  const PKCS7_CTX * p7ctx = ((void *)0);
  if (p12 != ((void *)0)) {
    p7ctx = ossl_pkcs12_get0_pkcs7ctx(*p12);
    if (p7ctx != ((void *)0)) {
      libctx = ossl_pkcs7_ctx_get0_libctx(p7ctx);
      propq = ossl_pkcs7_ctx_get0_propq(p7ctx);
    }
  }
  return ASN1_item_d2i_fp_ex((PKCS12_it()), fp, p12, libctx, propq);
}

c_tu_end sourceTU

end OpenSSL.CryptoPkcs12.P12Utl
