import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAsn1.AStrex

open C99

c_tu_begin sourceTU "crypto/asn1/a_strex.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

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

c_pp "extern int snprintf(char *restrict, size_t, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int snprintf(char * __s, size_t __maxlen, const char * __format, ...);

c_pp "extern unsigned long fwrite(const void *restrict, size_t, size_t, FILE *restrict) __attribute__((nonnull(4)));"
c_proto extern unsigned long fwrite(const void * __ptr, size_t __size, size_t __n, FILE * __s);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_fn static inline __uint16_t __bswap_16(__uint16_t __bsx) {
  return ((__uint16_t)((((__bsx) >> 8) & 255) | (((__bsx) & 255) << 8)));
}

c_fn static inline __uint32_t __bswap_32(__uint32_t __bsx) {
  return ((((__bsx) & 4278190080U) >> 24) | (((__bsx) & 16711680U) >> 8) | (((__bsx) & 65280U) << 8) | (((__bsx) & 255U) << 24));
}

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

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

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct X509_name_st;

c_typedef struct X509_name_st X509_NAME;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto BIO * BIO_new_fp(FILE * stream, int close_flag);

c_proto int BIO_free(BIO * a);

c_proto int BIO_write(BIO * b, const void * data, int dlen);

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

c_proto extern int i2d_ASN1_TYPE(const ASN1_TYPE * a, unsigned char * * out);

c_proto const char * ASN1_tag2str(int tag);

c_proto int ASN1_mbstring_copy(ASN1_STRING * * out, const unsigned char * in, int len, int inform, unsigned long mask);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto size_t ossl_to_hex(char * buf, uint8_t n);

c_enum { SURROGATE_MIN = 55296U, SURROGATE_MAX = 57343U, UNICODE_MAX = 1114111U, UNICODE_LIMIT };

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
c_fn static inline const unsigned char * OPENSSL_load_u16_be(uint16_t * val, const unsigned char * in) {
  uint16_t t;
  memcpy((unsigned char *)&t, in, 2);
  *val = __bswap_16(t);
  return in + 2;
}

c_pp "__attribute__((unused))"
c_fn static inline const unsigned char * OPENSSL_load_u32_be(uint32_t * val, const unsigned char * in) {
  uint32_t t;
  memcpy((unsigned char *)&t, in, 4);
  *val = __bswap_32(t);
  return in + 4;
}

c_proto const char * OBJ_nid2ln(int n);

c_proto const char * OBJ_nid2sn(int n);

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_proto int OBJ_obj2txt(char * buf, int buf_len, const ASN1_OBJECT * a, int no_name);

c_fwd struct X509_name_entry_st;

c_typedef struct X509_name_entry_st X509_NAME_ENTRY;

c_proto int X509_NAME_print(BIO * bp, const X509_NAME * name, int obase);

c_proto int X509_NAME_entry_count(const X509_NAME * name);

c_proto const X509_NAME_ENTRY * X509_NAME_get_entry(const X509_NAME * name, int loc);

c_proto const ASN1_OBJECT * X509_NAME_ENTRY_get_object(const X509_NAME_ENTRY * ne);

c_proto const ASN1_STRING * X509_NAME_ENTRY_get_data(const X509_NAME_ENTRY * ne);

c_proto int X509_NAME_ENTRY_set(const X509_NAME_ENTRY * ne);

c_global static const unsigned short char_type[128] = {
  1026, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2,
  120, 0, 1, 40, 0, 0, 0, 16,
  1040, 1040, 33792, 25, 25, 16400, 8208, 16,
  4112, 4112, 4112, 4112, 4112, 4112, 4112, 4112,
  4112, 4112, 16, 9, 9, 16, 9, 16,
  0, 4112, 4112, 4112, 4112, 4112, 4112, 4112,
  4112, 4112, 4112, 4112, 4112, 4112, 4112, 4112,
  4112, 4112, 4112, 4112, 4112, 4112, 4112, 4112,
  4112, 4112, 4112, 0, 1025, 0, 0, 0,
  0, 4112, 4112, 4112, 4112, 4112, 4112, 4112,
  4112, 4112, 4112, 4112, 4112, 4112, 4112, 4112,
  4112, 4112, 4112, 4112, 4112, 4112, 4112, 4112,
  4112, 4112, 4112, 0, 0, 0, 0, 2
};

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

c_fn static int send_bio_chars(void * arg, const void * buf, int len) {
  if (!arg)
    return 1;
  if (BIO_write(arg, buf, len) != len)
    return 0;
  return 1;
}

c_fn static int send_fp_chars(void * arg, const void * buf, int len) {
  if (!arg)
    return 1;
  if (fwrite(buf, 1, len, arg) != (unsigned int)len)
    return 0;
  return 1;
}

c_typedef_fn int char_io(void *, const void *, int);

c_fn static int do_esc_char(uint32_t c, unsigned short flags, char * do_quotes, char_io * io_ch, void * arg) {
  unsigned short chflgs;
  unsigned char chtmp;
  char tmphex[19];
  if (c > UNICODE_MAX)
    return -1;
  if (c > 65535) {
    snprintf(tmphex, (sizeof((tmphex))), "\\W%08X", c);
    if (!io_ch(arg, tmphex, 10))
      return -1;
    return 10;
  }
  if (c > 255) {
    snprintf(tmphex, (sizeof((tmphex))), "\\U%04X", c);
    if (!io_ch(arg, tmphex, 6))
      return -1;
    return 6;
  }
  chtmp = (unsigned char)c;
  if (chtmp > 127)
    chflgs = flags & 4;
  else
    chflgs = char_type[chtmp] & flags;
  if (chflgs & (1 | 32 | 64)) {
    if (chflgs & 8) {
      if (do_quotes)
        *do_quotes = 1;
      if (!io_ch(arg, &chtmp, 1))
        return -1;
      return 1;
    }
    if (!io_ch(arg, "\\", 1))
      return -1;
    if (!io_ch(arg, &chtmp, 1))
      return -1;
    return 2;
  }
  if (chflgs & (2 | 4 | 1024)) {
    snprintf(tmphex, 11, "\\%02X", chtmp);
    if (!io_ch(arg, tmphex, 3))
      return -1;
    return 3;
  }
  if (chtmp == '\x5c' && (flags & (1 | 1024 | 8 | 2 | 4))) {
    if (!io_ch(arg, "\\\\", 2))
      return -1;
    return 2;
  }
  if (!io_ch(arg, &chtmp, 1))
    return -1;
  return 1;
}

c_fn static int do_buf(const unsigned char * buf, int buflen, int type, unsigned short flags, char * quotes, char_io * io_ch, void * arg) {
  int i;
  int outlen;
  int len;
  int charwidth;
  unsigned short orflags;
  const unsigned char * p;
  const unsigned char * q;
  uint32_t c;
  if (buflen < 0)
    return -1;
  if (buflen == 0)
    return 0;
  p = buf;
  q = buf + buflen;
  outlen = 0;
  charwidth = type & 7;
  switch (charwidth) {
  case 4:
    if (buflen & 3) {
      (ERR_new(), ERR_set_debug("crypto/asn1/a_strex.c", 160, __func__), ERR_set_error)((13), (133), ((void *)0));
      return -1;
    }
  break;
  case 2:
    if (buflen & 1) {
      (ERR_new(), ERR_set_debug("crypto/asn1/a_strex.c", 166, __func__), ERR_set_error)((13), (129), ((void *)0));
      return -1;
    }
  break;
  default:
    break;
  }
  while (p != q) {
    uint16_t tmp;
    if (p == buf && flags & 1)
      orflags = 32;
    else
      orflags = 0;
    switch (charwidth) {
    case 4:
      p = OPENSSL_load_u32_be(&c, p);
    break;
    case 2:
      p = OPENSSL_load_u16_be(&tmp, p);
    c = tmp;
    break;
    case 1:
      c = *p++;
    break;
    case 0:
      i = ossl_utf8_getc_internal(p, buflen, &c);
    if (i < 0)
      return -1;
    buflen -= i;
    p += i;
    break;
    default:
      return -1;
    }
    if (p == q && flags & 1)
      orflags = 64;
    if (type & 8) {
      unsigned char utfbuf[6];
      int utflen = ossl_utf8_putc_internal(utfbuf, (sizeof((utfbuf))), c);
      if (utflen < 0)
        return -1;
      for (i = 0; i < utflen; i++) {
        len = do_esc_char(utfbuf[i], flags | orflags, quotes, io_ch, arg);
        if (len < 0)
          return -1;
        outlen += len;
      }
    } else {
      len = do_esc_char(c, flags | orflags, quotes, io_ch, arg);
      if (len < 0)
        return -1;
      outlen += len;
    }
  }
  return outlen;
}

c_fn static int do_hex_dump(char_io * io_ch, void * arg, unsigned char * buf, int buflen) {
  unsigned char * p;
  unsigned char * q;
  char hextmp[2];
  if (buflen < 0)
    return -1;
  if (buflen == 0)
    return 0;
  if (arg) {
    p = buf;
    q = buf + buflen;
    while (p != q) {
      ossl_to_hex(hextmp, *p);
      if (!io_ch(arg, hextmp, 2))
        return -1;
      p++;
    }
  }
  return buflen << 1;
}

c_fn static int do_dump(unsigned long lflags, char_io * io_ch, void * arg, const ASN1_STRING * str) {
  ASN1_TYPE t;
  unsigned char * der_buf;
  unsigned char * p;
  int outlen;
  int der_len;
  if (!io_ch(arg, "#", 1))
    return -1;
  if (!(lflags & 512)) {
    outlen = do_hex_dump(io_ch, arg, str->data, str->length);
    if (outlen < 0)
      return -1;
    return outlen + 1;
  }
  if (str->type == 6 || str->type == 1 || str->type == 5 || str->type == -1 || str->type == -4)
    return -1;
  t.type = str->type;
  t.value.ptr = (char *)str;
  der_len = i2d_ASN1_TYPE(&t, ((void *)0));
  if (der_len <= 0)
    return -1;
  if ((der_buf = CRYPTO_malloc(der_len, "crypto/asn1/a_strex.c", 298)) == ((void *)0))
    return -1;
  p = der_buf;
  i2d_ASN1_TYPE(&t, &p);
  outlen = do_hex_dump(io_ch, arg, der_buf, der_len);
  CRYPTO_free(der_buf, "crypto/asn1/a_strex.c", 303);
  if (outlen < 0)
    return -1;
  return outlen + 1;
}

c_global static const signed char tag2nbyte[31] = {
  -1, -1, -1, -1, -1, -1, -1, -1,
  -1, -1, -1, -1, 0, -1, -1, -1,
  -1, -1, 1, 1, 1, -1, 1, 1,
  1, -1, 1, -1, 4, -1, 2
};

c_fn static int do_print_ex(char_io * io_ch, void * arg, unsigned long lflags, const ASN1_STRING * str) {
  int outlen;
  int len;
  int type;
  char quotes;
  unsigned short flags;
  quotes = 0;
  flags = (unsigned short)(lflags & (1 | 1024 | 8 | 2 | 4));
  type = str->type;
  outlen = 0;
  if (lflags & 64) {
    const char * tagname;
    tagname = ASN1_tag2str(type);
    outlen += (int)strlen(tagname);
    if (!io_ch(arg, tagname, outlen) || !io_ch(arg, ":", 1))
      return -1;
    outlen++;
  }
  if (lflags & 128)
    type = -1;
  else
    if (lflags & 32)
      type = 1;
    else {
      if ((type > 0) && (type < 31))
        type = tag2nbyte[type];
      else
        type = -1;
      if ((type == -1) && !(lflags & 256))
        type = 1;
    }
  if (type == -1) {
    len = do_dump(lflags, io_ch, arg, str);
    if (len < 0 || len > 2147483647 - outlen)
      return -1;
    outlen += len;
    return outlen;
  }
  if (lflags & 16) {
    if (!type)
      type = 1;
    else
      type |= 8;
  }
  len = do_buf(str->data, str->length, type, flags, &quotes, io_ch, ((void *)0));
  if (len < 0 || len > 2147483647 - 2 - outlen)
    return -1;
  outlen += len;
  if (quotes)
    outlen += 2;
  if (!arg)
    return outlen;
  if (quotes && !io_ch(arg, "\"", 1))
    return -1;
  if (do_buf(str->data, str->length, type, flags, ((void *)0), io_ch, arg) < 0)
    return -1;
  if (quotes && !io_ch(arg, "\"", 1))
    return -1;
  return outlen;
}

c_fn static int do_indent(char_io * io_ch, void * arg, int indent) {
  int i;
  for (i = 0; i < indent; i++)
    if (!io_ch(arg, " ", 1))
      return 0;
  return 1;
}

c_fn static int do_name_ex(char_io * io_ch, void * arg, const X509_NAME * n, int indent, unsigned long flags) {
  int i;
  int prev = -1;
  int orflags;
  int cnt;
  int fn_opt;
  int fn_nid;
  const ASN1_OBJECT * fn;
  const ASN1_STRING * val;
  const X509_NAME_ENTRY * ent;
  char objtmp[80];
  const char * objbuf;
  int outlen;
  int len;
  int err = 0;
  char * sep_dn;
  char * sep_mv;
  char * sep_eq;
  int sep_dn_len;
  int sep_mv_len;
  int sep_eq_len;
  if (indent < 0)
    indent = 0;
  outlen = indent;
  if (!do_indent(io_ch, arg, indent))
    return -1;
  switch (flags & (15 << 16)) {
  case (4 << 16):
    sep_dn = "\x0a";
  sep_dn_len = 1;
  sep_mv = " + ";
  sep_mv_len = 3;
  break;
  case (1 << 16):
    sep_dn = ",";
  sep_dn_len = 1;
  sep_mv = "+";
  sep_mv_len = 1;
  indent = 0;
  break;
  case (2 << 16):
    sep_dn = ", ";
  sep_dn_len = 2;
  sep_mv = " + ";
  sep_mv_len = 3;
  indent = 0;
  break;
  case (3 << 16):
    sep_dn = "; ";
  sep_dn_len = 2;
  sep_mv = " + ";
  sep_mv_len = 3;
  indent = 0;
  break;
  default:
    return -1;
  }
  if (flags & (1 << 23)) {
    sep_eq = " = ";
    sep_eq_len = 3;
  } else {
    sep_eq = "=";
    sep_eq_len = 1;
  }
  fn_opt = flags & (3 << 21);
  cnt = X509_NAME_entry_count(n);
  for (i = 0; i < cnt; i++) {
    if (flags & (1 << 20))
      ent = X509_NAME_get_entry(n, cnt - i - 1);
    else
      ent = X509_NAME_get_entry(n, i);
    if (prev != -1) {
      if (prev == X509_NAME_ENTRY_set(ent)) {
        if (!io_ch(arg, sep_mv, sep_mv_len))
          return -1;
        outlen = safe_add_int(outlen, sep_mv_len, &err);
        if (err != 0)
          return -1;
      } else {
        if (!io_ch(arg, sep_dn, sep_dn_len))
          return -1;
        outlen = safe_add_int(outlen, sep_dn_len, &err);
        if (err != 0)
          return -1;
        if (!do_indent(io_ch, arg, indent))
          return -1;
        outlen = safe_add_int(outlen, indent, &err);
        if (err != 0)
          return -1;
      }
    }
    prev = X509_NAME_ENTRY_set(ent);
    fn = X509_NAME_ENTRY_get_object(ent);
    val = X509_NAME_ENTRY_get_data(ent);
    fn_nid = OBJ_obj2nid(fn);
    if (fn_opt != (3 << 21)) {
      int objlen;
      int fld_len;
      if ((fn_opt == (2 << 21)) || (fn_nid == 0)) {
        OBJ_obj2txt(objtmp, (sizeof((objtmp))), fn, 1);
        fld_len = 0;
        objbuf = objtmp;
      } else {
        if (fn_opt == 0) {
          fld_len = 10;
          objbuf = OBJ_nid2sn(fn_nid);
        } else
          if (fn_opt == (1 << 21)) {
            fld_len = 25;
            objbuf = OBJ_nid2ln(fn_nid);
          } else {
            fld_len = 0;
            objbuf = "";
          }
        if (objbuf == ((void *)0)) {
          OBJ_obj2txt(objtmp, (sizeof((objtmp))), fn, 1);
          fld_len = 0;
          objbuf = objtmp;
        }
      }
      objlen = (int)strlen(objbuf);
      if (!io_ch(arg, objbuf, objlen))
        return -1;
      if ((objlen < fld_len) && (flags & (1 << 25))) {
        if (!do_indent(io_ch, arg, fld_len - objlen))
          return -1;
        outlen = safe_add_int(outlen, fld_len - objlen, &err);
        if (err != 0)
          return -1;
      }
      if (!io_ch(arg, sep_eq, sep_eq_len))
        return -1;
      outlen = safe_add_int(outlen, objlen, &err);
      if (err != 0)
        return -1;
      outlen = safe_add_int(outlen, sep_eq_len, &err);
      if (err != 0)
        return -1;
    }
    if ((fn_nid == 0) && (flags & (1 << 24)))
      orflags = 128;
    else
      orflags = 0;
    len = do_print_ex(io_ch, arg, flags | orflags, val);
    if (len < 0)
      return -1;
    outlen = safe_add_int(outlen, len, &err);
    if (err != 0)
      return -1;
  }
  return outlen;
}

c_fn int X509_NAME_print_ex(BIO * out, const X509_NAME * nm, int indent, unsigned long flags) {
  if (flags == 0)
    return X509_NAME_print(out, nm, indent);
  return do_name_ex(send_bio_chars, out, nm, indent, flags);
}

c_fn int X509_NAME_print_ex_fp(FILE * fp, const X509_NAME * nm, int indent, unsigned long flags) {
  if (flags == 0) {
    BIO * btmp;
    int ret;
    btmp = BIO_new_fp(fp, 0);
    if (!btmp)
      return -1;
    ret = X509_NAME_print(btmp, nm, indent);
    BIO_free(btmp);
    return ret;
  }
  return do_name_ex(send_fp_chars, fp, nm, indent, flags);
}

c_fn int ASN1_STRING_print_ex(BIO * out, const ASN1_STRING * str, unsigned long flags) {
  return do_print_ex(send_bio_chars, out, flags, str);
}

c_fn int ASN1_STRING_print_ex_fp(FILE * fp, const ASN1_STRING * str, unsigned long flags) {
  return do_print_ex(send_fp_chars, fp, flags, str);
}

c_fn int ASN1_STRING_to_UTF8(unsigned char * * out, const ASN1_STRING * in) {
  ASN1_STRING stmp;
  ASN1_STRING * str = &stmp;
  int mbflag;
  int type;
  int ret;
  if (!in)
    return -1;
  type = in->type;
  if ((type < 0) || (type > 30))
    return -1;
  mbflag = tag2nbyte[type];
  if (mbflag == -1)
    return -1;
  mbflag |= 4096;
  stmp.data = ((void *)0);
  stmp.length = 0;
  stmp.flags = 0;
  ret = ASN1_mbstring_copy(&str, in->data, in->length, mbflag, 8192);
  if (ret < 0)
    return ret;
  *out = stmp.data;
  return stmp.length;
}

c_tu_end sourceTU

end OpenSSL.CryptoAsn1.AStrex
