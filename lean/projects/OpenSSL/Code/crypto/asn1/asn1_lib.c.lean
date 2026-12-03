import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAsn1.Asn1Lib

open C99

c_tu_begin sourceTU "crypto/asn1/asn1_lib.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_typedef __uint8_t uint8_t;

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_UTF8STRING;

c_typedef struct asn1_string_st ASN1_STRING;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto void * CRYPTO_realloc(void * addr, size_t num, const char * file, int line);

c_proto ASN1_STRING * ASN1_STRING_new(void);

c_proto void ASN1_STRING_free(ASN1_STRING * a);

c_proto int ASN1_STRING_copy(ASN1_STRING * dst, const ASN1_STRING * str);

c_proto ASN1_STRING * ASN1_STRING_type_new(int type);

c_proto int ASN1_STRING_set1_data(ASN1_STRING * str, const uint8_t * data, size_t len);

c_proto size_t ASN1_STRING_get_length(const ASN1_STRING * x);

c_proto const unsigned char * ASN1_STRING_get0_data(const ASN1_STRING * x);

c_fwd struct stack_st_ASN1_UTF8STRING;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_ASN1_UTF8STRING_sk_type(const struct stack_st_ASN1_UTF8STRING * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_struct asn1_string_st {
  int length;
  int type;
  unsigned char * data;
  long flags;
};

c_proto void ossl_asn1_bit_string_clear_unused_bits(ASN1_STRING * str);

c_proto int ossl_asn1_string_set1_data(ASN1_STRING * str, const uint8_t * data, size_t len);

c_proto void ossl_asn1_string_free_internal(ASN1_STRING * a, int clear, int embed);

c_proto int ossl_asn1_string_set_internal(ASN1_STRING * str, const uint8_t * data, int len_in, int add_nul_byte);

c_proto static int asn1_get_length(const unsigned char * * pp, int * inf, long * rl, long max);

c_proto static void asn1_put_length(unsigned char * * pp, int length);

c_fn static int _asn1_check_infinite_end(const unsigned char * * p, long len) {
  if (len <= 0) {
    return 1;
  } else {
    if ((len >= 2) && ((*p)[0] == 0) && ((*p)[1] == 0)) {
      (*p) += 2;
      return 1;
    }
  }
  return 0;
}

c_fn int ASN1_check_infinite_end(unsigned char * * p, long len) {
  return _asn1_check_infinite_end((const unsigned char * *)p, len);
}

c_fn int ASN1_const_check_infinite_end(const unsigned char * * p, long len) {
  return _asn1_check_infinite_end(p, len);
}

c_fn int ASN1_get_object(const unsigned char * * pp, long * plength, int * ptag, int * pclass, long omax) {
  int i;
  int ret;
  long len;
  const unsigned char * p = *pp;
  int tag;
  int xclass;
  int inf;
  long max = omax;
  if (omax <= 0) {
    (ERR_new(), ERR_set_debug("crypto/asn1/asn1_lib.c", 82, __func__), ERR_set_error)((13), (224), ((void *)0));
    return 128;
  }
  ret = (*p & 32);
  xclass = (*p & 192);
  i = *p & 31;
  if (i == 31) {
    p++;
    if (.-max == 0)
      goto err;
    len = 0;
    while (*p & 128) {
      len <<= 7L;
      len |= *(p++) & 127;
      if (.-max == 0)
        goto err;
      if (len > (2147483647 >> 7L))
        goto err;
    }
    len <<= 7L;
    len |= *(p++) & 127;
    tag = (int)len;
    if (.-max == 0)
      goto err;
  } else {
    tag = i;
    p++;
    if (.-max == 0)
      goto err;
  }
  *ptag = tag;
  *pclass = xclass;
  if (!asn1_get_length(&p, &inf, plength, max))
    goto err;
  if (inf && !(ret & 32))
    goto err;
  if (*plength > (omax - (p - *pp))) {
    (ERR_new(), ERR_set_debug("crypto/asn1/asn1_lib.c", 121, __func__), ERR_set_error)((13), (155), ((void *)0));
    ret |= 128;
  }
  *pp = p;
  return ret | inf;
  err:
  (ERR_new(), ERR_set_debug("crypto/asn1/asn1_lib.c", 131, __func__), ERR_set_error)((13), (123), ((void *)0));
  return 128;
}

c_fn static int asn1_get_length(const unsigned char * * pp, int * inf, long * rl, long max) {
  const unsigned char * p = *pp;
  unsigned long ret = 0;
  int i;
  if (max.- < 1)
    return 0;
  if (*p == 128) {
    *inf = 1;
    p++;
  } else {
    *inf = 0;
    i = *p & 127;
    if (*p++ & 128) {
      if (max < i)
        return 0;
      while (i > 0 && *p == 0) {
        p++;
        i.-;
      }
      if (i > (int)(sizeof(long)))
        return 0;
      while (i > 0) {
        ret <<= 8;
        ret |= *p++;
        i.-;
      }
      if (ret > 9223372036854775807L)
        return 0;
    } else {
      ret = i;
    }
  }
  *pp = p;
  *rl = (long)ret;
  return 1;
}

c_fn void ASN1_put_object(unsigned char * * pp, int constructed, int length, int tag, int xclass) {
  unsigned char * p = *pp;
  int i;
  int ttag;
  i = (constructed) ? 32 : 0;
  i |= (xclass & 192);
  if (tag < 31) {
    *(p++) = i | (tag & 31);
  } else {
    *(p++) = i | 31;
    for (i = 0, ttag = tag; ttag > 0; i++)
      ttag >>= 7;
    ttag = i;
    while (i.- > 0) {
      p[i] = tag & 127;
      if (i != (ttag - 1))
        p[i] |= 128;
      tag >>= 7;
    }
    p += ttag;
  }
  if (constructed == 2)
    *(p++) = 128;
  else
    asn1_put_length(&p, length);
  *pp = p;
}

c_fn int ASN1_put_eoc(unsigned char * * pp) {
  unsigned char * p = *pp;
  *p++ = 0;
  *p++ = 0;
  *pp = p;
  return 2;
}

c_fn static void asn1_put_length(unsigned char * * pp, int length) {
  unsigned char * p = *pp;
  int i;
  int len;
  if (length <= 127) {
    *(p++) = (unsigned char)length;
  } else {
    len = length;
    for (i = 0; len > 0; i++)
      len >>= 8;
    *(p++) = i | 128;
    len = i;
    while (i.- > 0) {
      p[i] = length & 255;
      length >>= 8;
    }
    p += len;
  }
  *pp = p;
}

c_fn int ASN1_object_size(int constructed, int length, int tag) {
  int ret = 1;
  if (length < 0)
    return -1;
  if (tag >= 31) {
    while (tag > 0) {
      tag >>= 7;
      ret++;
    }
  }
  if (constructed == 2) {
    ret += 3;
  } else {
    ret++;
    if (length > 127) {
      int tmplen = length;
      while (tmplen > 0) {
        tmplen >>= 8;
        ret++;
      }
    }
  }
  if (ret >= 2147483647 - length)
    return -1;
  return ret + length;
}

c_fn void ossl_asn1_bit_string_clear_unused_bits(ASN1_STRING * str) {
  str->flags &= ~7;
  str->flags &= ~8;
}

c_fn void ossl_asn1_bit_string_set_unused_bits(ASN1_STRING * str, unsigned int num) {
  ossl_asn1_bit_string_clear_unused_bits(str);
  str->flags |= 8 | (num & 7);
}

c_fn int ASN1_STRING_copy(ASN1_STRING * dst, const ASN1_STRING * str) {
  if (str == ((void *)0) || str->length < 0)
    return 0;
  dst->type = str->type;
  if (!ossl_asn1_string_set_internal(dst, str->data, str->length, 1))
    return 0;
  dst->flags &= 128;
  dst->flags |= str->flags & ~128;
  return 1;
}

c_fn ASN1_STRING * ASN1_STRING_dup(const ASN1_STRING * str) {
  ASN1_STRING * ret;
  if (!str)
    return ((void *)0);
  ret = ASN1_STRING_new();
  if (ret == ((void *)0))
    return ((void *)0);
  if (!ASN1_STRING_copy(ret, str)) {
    ASN1_STRING_free(ret);
    return ((void *)0);
  }
  return ret;
}

c_fn static void poison_terminator(uint8_t * p) {
}

c_fn static void unpoison_terminator(uint8_t * p) {
}

c_fn static void unpoison_buffer(uint8_t * buf, size_t buf_len) {
}

c_fn int ossl_asn1_string_set_internal(ASN1_STRING * str, const uint8_t * data, int len_in, int add_nul_byte) {
  size_t len;
  size_t alloc_len;
  if (len_in < -1) {
    (ERR_new(), ERR_set_debug("crypto/asn1/asn1_lib.c", 399, __func__), ERR_set_error)((13), (224), ((void *)0));
    return 0;
  }
  if (len_in == -1) {
    if (data == ((void *)0))
      return 0;
    len = strlen((const char *)data);
  } else {
    len = (size_t)len_in;
  }
  alloc_len = add_nul_byte ? len + 1 : len;
  if (alloc_len > 2147483647) {
    (ERR_new(), ERR_set_debug("crypto/asn1/asn1_lib.c", 416, __func__), ERR_set_error)((13), (223), ((void *)0));
    return 0;
  }
  if ((str->flags & 256)) {
    str->data = ((void *)0);
    str->length = 0;
    str->flags &= ~256;
  }
  if (alloc_len == 0) {
    CRYPTO_free(str->data, "crypto/asn1/asn1_lib.c", 428);
    str->data = ((void *)0);
    str->length = 0;
    return 1;
  }
  if (data != ((void *)0)) {
    uint8_t * c = CRYPTO_malloc(alloc_len, "crypto/asn1/asn1_lib.c", 435);
    if (c == ((void *)0))
      return 0;
    if (len > 0)
      memcpy(c, data, len);
    CRYPTO_free(str->data, "crypto/asn1/asn1_lib.c", 441);
    str->data = c;
  } else
    if ((size_t)str->length != alloc_len) {
      uint8_t * c;
      c = CRYPTO_realloc(str->data, alloc_len, "crypto/asn1/asn1_lib.c", 445);
      if (c == ((void *)0))
        return 0;
      str->data = c;
      unpoison_buffer(str->data, alloc_len);
    }
  str->length = (int)len;
  if (add_nul_byte) {
    unpoison_terminator(&str->data[len]);
    if (data != ((void *)0))
      str->data[len] = '\x00';
    poison_terminator(&str->data[len]);
  }
  ossl_asn1_bit_string_clear_unused_bits(str);
  return 1;
}

c_fn int ASN1_STRING_set(ASN1_STRING * str, const void * _data, int len_in) {
  return ossl_asn1_string_set_internal(str, (const uint8_t *)_data, len_in, 1);
}

c_fn void ASN1_STRING_set0(ASN1_STRING * str, void * data, int len) {
  if (str->data != data && !(str->flags & 256)) {
    if (str->length > 0)
      CRYPTO_clear_free(str->data, str->length, "crypto/asn1/asn1_lib.c", 482);
    else
      CRYPTO_free(str->data, "crypto/asn1/asn1_lib.c", 484);
  }
  str->flags &= ~256;
  str->data = data;
  str->length = len < 0 ? 0 : len;
}

c_fn int ASN1_STRING_set1_data(ASN1_STRING * str, const uint8_t * data, size_t len_in) {
  if (str->type == 3) {
    (ERR_new(), ERR_set_debug("crypto/asn1/asn1_lib.c", 494, __func__), ERR_set_error)((13), (175), ((void *)0));
    return 0;
  }
  if (len_in > 2147483647) {
    (ERR_new(), ERR_set_debug("crypto/asn1/asn1_lib.c", 499, __func__), ERR_set_error)((13), (223), ((void *)0));
    return 0;
  }
  return ossl_asn1_string_set_internal(str, data, (int)len_in, 0);
}

c_fn int ASN1_STRING_set1_string(ASN1_STRING * str, const char * c_string) {
  return ASN1_STRING_set1_data(str, (const uint8_t *)c_string, strlen(c_string));
}

c_fn int ossl_asn1_string_set1_data(ASN1_STRING * str, const uint8_t * data, size_t len_in) {
  if (str->type == 3) {
    (ERR_new(), ERR_set_debug("crypto/asn1/asn1_lib.c", 515, __func__), ERR_set_error)((13), (175), ((void *)0));
    return 0;
  }
  if (len_in > 2147483647) {
    (ERR_new(), ERR_set_debug("crypto/asn1/asn1_lib.c", 520, __func__), ERR_set_error)((13), (223), ((void *)0));
    return 0;
  }
  return ossl_asn1_string_set_internal(str, data, (int)len_in, 1);
}

c_fn int ossl_asn1_string_set1_string(ASN1_STRING * str, const char * c_string) {
  return ossl_asn1_string_set1_data(str, (const uint8_t *)c_string, strlen(c_string));
}

c_fn ASN1_STRING * ASN1_STRING_new(void) {
  return ASN1_STRING_type_new(4);
}

c_fn ASN1_STRING * ASN1_STRING_type_new(int type) {
  ASN1_STRING * ret;
  ret = CRYPTO_zalloc((sizeof((*ret))), "crypto/asn1/asn1_lib.c", 541);
  if (ret == ((void *)0))
    return ((void *)0);
  ret->type = type;
  return ret;
}

c_fn ASN1_STRING * ASN1_STRING_new_not_owned(int type, const uint8_t * data, size_t length) {
  ASN1_STRING * ret;
  if (type == 3)
    return ((void *)0);
  if (data == ((void *)0) || length == 0)
    return ((void *)0);
  if (length > 2147483647)
    return ((void *)0);
  ret = CRYPTO_zalloc((sizeof((*ret))), "crypto/asn1/asn1_lib.c", 562);
  if (ret == ((void *)0))
    return ((void *)0);
  ret->type = type;
  ret->data = (unsigned char *)data;
  ret->length = (int)length;
  ret->flags |= 256;
  return ret;
}

c_fn void ossl_asn1_string_free_internal(ASN1_STRING * a, int clear, int embed) {
  if (a == ((void *)0))
    return;
  if ((a->flags & 256)) {
    a->data = ((void *)0);
    a->length = 0;
    a->flags &= ~256;
  }
  if (!(a->flags & 16)) {
    if (clear && a->length > 0)
      CRYPTO_clear_free(a->data, a->length, "crypto/asn1/asn1_lib.c", 587);
    else
      CRYPTO_free(a->data, "crypto/asn1/asn1_lib.c", 589);
  }
  if (!embed && !(a->flags & 128)) {
    if (clear)
      CRYPTO_clear_free(a, (sizeof((*a))), "crypto/asn1/asn1_lib.c", 597);
    else
      CRYPTO_free(a, "crypto/asn1/asn1_lib.c", 599);
  }
}

c_fn void ASN1_STRING_free(ASN1_STRING * a) {
  if (a == ((void *)0))
    return;
  ossl_asn1_string_free_internal(a, 0, a->flags & 128);
}

c_fn void ASN1_STRING_clear_free(ASN1_STRING * a) {
  if (a == ((void *)0))
    return;
  ossl_asn1_string_free_internal(a, 1, a->flags & 128);
}

c_fn int ASN1_STRING_cmp(const ASN1_STRING * a, const ASN1_STRING * b) {
  int i;
  i = (a->length - b->length);
  if (i == 0) {
    if (a->length != 0)
      i = memcmp(a->data, b->data, a->length);
    if (i == 0)
      return a->type - b->type;
    else
      return i;
  } else {
    return i;
  }
}

c_fn int ASN1_STRING_length(const ASN1_STRING * x) {
  return x->length;
}

c_fn size_t ASN1_STRING_get_length(const ASN1_STRING * x) {
  return x->length >= 0 ? (size_t)x->length : 0U;
}

c_fn void ASN1_STRING_length_set(ASN1_STRING * x, int len) {
  x->length = len;
}

c_fn int ASN1_STRING_type(const ASN1_STRING * x) {
  return x->type;
}

c_fn const unsigned char * ASN1_STRING_get0_data(const ASN1_STRING * x) {
  return x->data;
}

c_fn char * ossl_sk_ASN1_UTF8STRING2text(struct stack_st_ASN1_UTF8STRING * text, const char * sep, size_t max_len) {
  int i;
  ASN1_UTF8STRING * current;
  size_t length = 0;
  size_t sep_len;
  char * result = ((void *)0);
  char * p;
  if (sep == ((void *)0))
    sep = "";
  sep_len = strlen(sep);
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_ASN1_UTF8STRING_sk_type(text)); i++) {
    current = ((ASN1_UTF8STRING *)OPENSSL_sk_value(ossl_check_const_ASN1_UTF8STRING_sk_type(text), (i)));
    if (i > 0)
      length += sep_len;
    length += ASN1_STRING_get_length(current);
    if (max_len != 0 && length > max_len)
      return ((void *)0);
  }
  if ((result = CRYPTO_malloc(length + 1, "crypto/asn1/asn1_lib.c", 686)) == ((void *)0))
    return ((void *)0);
  p = result;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_ASN1_UTF8STRING_sk_type(text)); i++) {
    current = ((ASN1_UTF8STRING *)OPENSSL_sk_value(ossl_check_const_ASN1_UTF8STRING_sk_type(text), (i)));
    length = ASN1_STRING_get_length(current);
    if (i > 0 && sep_len > 0) {
      memcpy(p, sep, sep_len);
      p += sep_len;
    }
    if (length > 0) {
      memcpy(p, ASN1_STRING_get0_data(current), length);
      p += length;
    }
  }
  *p = '\x00';
  return result;
}

c_tu_end sourceTU

end OpenSSL.CryptoAsn1.Asn1Lib
