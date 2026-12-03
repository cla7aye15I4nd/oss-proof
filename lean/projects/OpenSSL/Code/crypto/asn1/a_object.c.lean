import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAsn1.AObject

open C99

c_tu_begin sourceTU "crypto/asn1/a_object.c"


c_typedef unsigned long size_t;

c_proto int ossl_isdigit(int c);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_fwd struct asn1_object_st;

c_typedef struct asn1_object_st ASN1_OBJECT;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto int BIO_write(BIO * b, const void * data, int dlen);

c_proto int BIO_dump(BIO * b, const void * bytes, int len);

c_typedef unsigned long BN_ULONG;

c_proto int BN_num_bits(const BIGNUM * a);

c_proto BIGNUM * BN_new(void);

c_proto BN_ULONG BN_div_word(BIGNUM * a, BN_ULONG w);

c_proto int BN_mul_word(BIGNUM * a, BN_ULONG w);

c_proto int BN_add_word(BIGNUM * a, BN_ULONG w);

c_proto int BN_set_word(BIGNUM * a, BN_ULONG w);

c_proto void BN_free(BIGNUM * a);

c_proto void ASN1_OBJECT_free(ASN1_OBJECT * a);

c_proto int i2t_ASN1_OBJECT(char * buf, int buf_len, const ASN1_OBJECT * a);

c_proto int ASN1_get_object(const unsigned char * * pp, long * plength, int * ptag, int * pclass, long omax);

c_proto void ASN1_put_object(unsigned char * * pp, int constructed, int length, int tag, int xclass);

c_proto int ASN1_object_size(int constructed, int length, int tag);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto extern ASN1_OBJECT * OBJ_dup(const ASN1_OBJECT * a);

c_proto ASN1_OBJECT * OBJ_nid2obj(int n);

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_proto int OBJ_obj2txt(char * buf, int buf_len, const ASN1_OBJECT * a, int no_name);

c_struct asn1_object_st {
  const char * sn;
  const char * ln;
  int nid;
  int length;
  const unsigned char * data;
  int flags;
};

c_proto ASN1_OBJECT * ossl_asn1_object_new(void);

c_proto ASN1_OBJECT * ossl_c2i_ASN1_OBJECT(ASN1_OBJECT * * a, const unsigned char * * pp, long length);

c_fn int i2d_ASN1_OBJECT(const ASN1_OBJECT * a, unsigned char * * pp) {
  unsigned char * p;
  unsigned char * allocated = ((void *)0);
  int objsize;
  if ((a == ((void *)0)) || (a->data == ((void *)0)))
    return 0;
  objsize = ASN1_object_size(0, a->length, 6);
  if (pp == ((void *)0) || objsize == -1)
    return objsize;
  if (*pp == ((void *)0)) {
    if ((p = allocated = CRYPTO_malloc(objsize, "crypto/asn1/a_object.c", 34)) == ((void *)0))
      return 0;
  } else {
    p = *pp;
  }
  ASN1_put_object(&p, 0, a->length, 6, 0);
  memcpy(p, a->data, a->length);
  *pp = allocated != ((void *)0) ? allocated : p + a->length;
  return objsize;
}

c_fn int a2d_ASN1_OBJECT(unsigned char * out, int olen, const char * buf, int num) {
  int i;
  int first;
  int len = 0;
  int use_bn;
  char c;
  char ftmp[24];
  char * tmp = ftmp;
  int tmpsize = (sizeof((ftmp)));
  const char * p;
  unsigned long l;
  BIGNUM * bl = ((void *)0);
  if (num == 0 || num < -1 || buf == ((void *)0)) {
    return 0;
  } else
    if (num == -1) {
      size_t num_s = strlen(buf);
      if (num_s >= 2147483647) {
        (ERR_new(), ERR_set_debug("crypto/asn1/a_object.c", 67, __func__), ERR_set_error)((13), (231), ((void *)0));
        goto err;
      }
      num = (int)num_s;
    }
  p = buf;
  c = *(p++);
  num.-;
  if ((c >= '0') && (c <= '2')) {
    first = c - '0';
  } else {
    (ERR_new(), ERR_set_debug("crypto/asn1/a_object.c", 79, __func__), ERR_set_error)((13), (122), ((void *)0));
    goto err;
  }
  if (num <= 0) {
    (ERR_new(), ERR_set_debug("crypto/asn1/a_object.c", 84, __func__), ERR_set_error)((13), (138), ((void *)0));
    goto err;
  }
  c = *(p++);
  num.-;
  for (; ; ) {
    if (num <= 0)
      break;
    if ((c != '.') && (c != ' ')) {
      (ERR_new(), ERR_set_debug("crypto/asn1/a_object.c", 93, __func__), ERR_set_error)((13), (131), ((void *)0));
      goto err;
    }
    l = 0;
    use_bn = 0;
    for (; ; ) {
      if (num <= 0)
        break;
      num.-;
      c = *(p++);
      if ((c == ' ') || (c == '.'))
        break;
      if (!ossl_isdigit(c)) {
        (ERR_new(), ERR_set_debug("crypto/asn1/a_object.c", 106, __func__), ERR_set_error)((13), (130), ((void *)0));
        goto err;
      }
      if (!use_bn && l >= (((9223372036854775807L * 2UL + 1UL) - 80) / 10L)) {
        use_bn = 1;
        if (bl == ((void *)0))
          bl = BN_new();
        if (bl == ((void *)0) || !BN_set_word(bl, l))
          goto err;
      }
      if (use_bn) {
        if (!BN_mul_word(bl, 10L) || !BN_add_word(bl, c - '0'))
          goto err;
      } else
        l = l * 10L + (long)(c - '0');
    }
    if (len == 0) {
      if ((first < 2) && (l >= 40)) {
        (ERR_new(), ERR_set_debug("crypto/asn1/a_object.c", 125, __func__), ERR_set_error)((13), (147), ((void *)0));
        goto err;
      }
      if (use_bn) {
        if (!BN_add_word(bl, first * 40))
          goto err;
      } else
        l += (long)first * 40;
    }
    i = 0;
    if (use_bn) {
      int blsize;
      blsize = BN_num_bits(bl);
      blsize = (blsize + 6) / 7;
      if (blsize > tmpsize) {
        if (tmp != ftmp)
          CRYPTO_free(tmp, "crypto/asn1/a_object.c", 141);
        tmpsize = blsize + 32;
        tmp = CRYPTO_malloc(tmpsize, "crypto/asn1/a_object.c", 143);
        if (tmp == ((void *)0))
          goto err;
      }
      while (blsize.-) {
        BN_ULONG t = BN_div_word(bl, 128L);
        if (t == (BN_ULONG)-1)
          goto err;
        tmp[i++] = (unsigned char)t;
      }
    } else {
      for (; ; ) {
        tmp[i++] = (unsigned char)l & 127;
        l >>= 7L;
        if (l == 0L)
          break;
      }
    }
    if (out != ((void *)0)) {
      if (len + i > olen) {
        (ERR_new(), ERR_set_debug("crypto/asn1/a_object.c", 164, __func__), ERR_set_error)((13), (107), ((void *)0));
        goto err;
      }
      while (.-i > 0)
        out[len++] = tmp[i] | 128;
      out[len++] = tmp[0];
    } else
      len += i;
  }
  if (tmp != ftmp)
    CRYPTO_free(tmp, "crypto/asn1/a_object.c", 174);
  BN_free(bl);
  return len;
  err:
  if (tmp != ftmp)
    CRYPTO_free(tmp, "crypto/asn1/a_object.c", 179);
  BN_free(bl);
  return 0;
}

c_fn int i2t_ASN1_OBJECT(char * buf, int buf_len, const ASN1_OBJECT * a) {
  return OBJ_obj2txt(buf, buf_len, a, 0);
}

c_fn int i2a_ASN1_OBJECT(BIO * bp, const ASN1_OBJECT * a) {
  char buf[80];
  char * p = buf;
  int i;
  if ((a == ((void *)0)) || (a->data == ((void *)0)))
    return BIO_write(bp, "NULL", 4);
  i = i2t_ASN1_OBJECT(buf, (sizeof((buf))), a);
  if (i > (int)((sizeof((buf))) - 1)) {
    if (i > 2147483647 - 1) {
      (ERR_new(), ERR_set_debug("crypto/asn1/a_object.c", 199, __func__), ERR_set_error)((13), (231), ((void *)0));
      return -1;
    }
    if ((p = CRYPTO_malloc(i + 1, "crypto/asn1/a_object.c", 202)) == ((void *)0))
      return -1;
    i2t_ASN1_OBJECT(p, i + 1, a);
  }
  if (i <= 0) {
    i = BIO_write(bp, "<INVALID>", 9);
    if (i > 0)
      i += BIO_dump(bp, (const char *)a->data, a->length);
    return i;
  }
  BIO_write(bp, p, i);
  if (p != buf)
    CRYPTO_free(p, "crypto/asn1/a_object.c", 214);
  return i;
}

c_fn ASN1_OBJECT * d2i_ASN1_OBJECT(ASN1_OBJECT * * a, const unsigned char * * pp, long length) {
  const unsigned char * p;
  long len;
  int tag;
  int xclass;
  int inf;
  int i;
  ASN1_OBJECT * ret = ((void *)0);
  p = *pp;
  inf = ASN1_get_object(&p, &len, &tag, &xclass, length);
  if (inf & 128) {
    i = 102;
    goto err;
  }
  if (tag != 6) {
    i = 116;
    goto err;
  }
  ret = ossl_c2i_ASN1_OBJECT(a, &p, len);
  if (ret)
    *pp = p;
  return ret;
  err:
  (ERR_new(), ERR_set_debug("crypto/asn1/a_object.c", 242, __func__), ERR_set_error)((13), (i), ((void *)0));
  return ((void *)0);
}

c_fn ASN1_OBJECT * ossl_c2i_ASN1_OBJECT(ASN1_OBJECT * * a, const unsigned char * * pp, long len) {
  ASN1_OBJECT * ret = ((void *)0);
  ASN1_OBJECT tobj;
  const unsigned char * p;
  unsigned char * data;
  int i;
  int length;
  if (len <= 0 || len > 2147483647 || pp == ((void *)0) || (p = *pp) == ((void *)0) || p[len - 1] & 128) {
    (ERR_new(), ERR_set_debug("crypto/asn1/a_object.c", 260, __func__), ERR_set_error)((13), (216), ((void *)0));
    return ((void *)0);
  }
  length = (int)len;
  tobj.nid = 0;
  tobj.data = p;
  tobj.length = length;
  tobj.flags = 0;
  i = OBJ_obj2nid(&tobj);
  if (i != 0) {
    ret = OBJ_nid2obj(i);
    if (a) {
      ASN1_OBJECT_free(*a);
      *a = ret;
    }
    *pp += len;
    return ret;
  }
  for (i = 0; i < length; i++, p++) {
    if (*p == 128 && (!i || !(p[-1] & 128))) {
      (ERR_new(), ERR_set_debug("crypto/asn1/a_object.c", 290, __func__), ERR_set_error)((13), (216), ((void *)0));
      return ((void *)0);
    }
  }
  if ((a == ((void *)0)) || ((*a) == ((void *)0)) || !((*a)->flags & 1)) {
    if ((ret = ossl_asn1_object_new()) == ((void *)0))
      return ((void *)0);
  } else {
    ret = (*a);
  }
  p = *pp;
  data = (unsigned char *)ret->data;
  ret->data = ((void *)0);
  if ((data == ((void *)0)) || (ret->length < length)) {
    ret->length = 0;
    CRYPTO_free(data, "crypto/asn1/a_object.c", 309);
    data = CRYPTO_malloc(length, "crypto/asn1/a_object.c", 310);
    if (data == ((void *)0))
      goto err;
    ret->flags |= 8;
  }
  memcpy(data, p, length);
  if ((ret->flags & 4) != 0) {
    CRYPTO_free((char *)ret->sn, "crypto/asn1/a_object.c", 318);
    CRYPTO_free((char *)ret->ln, "crypto/asn1/a_object.c", 319);
    ret->flags &= ~4;
  }
  ret->data = data;
  ret->length = length;
  ret->sn = ((void *)0);
  ret->ln = ((void *)0);
  p += length;
  if (a != ((void *)0))
    (*a) = ret;
  *pp = p;
  return ret;
  err:
  (ERR_new(), ERR_set_debug("crypto/asn1/a_object.c", 335, __func__), ERR_set_error)((13), (i), ((void *)0));
  if ((a == ((void *)0)) || (*a != ret))
    ASN1_OBJECT_free(ret);
  return ((void *)0);
}

c_fn ASN1_OBJECT * ASN1_OBJECT_new(void) {
  return ((void *)0);
}

c_fn ASN1_OBJECT * ossl_asn1_object_new(void) {
  ASN1_OBJECT * ret;
  ret = CRYPTO_zalloc((sizeof((*ret))), "crypto/asn1/a_object.c", 352);
  if (ret == ((void *)0))
    return ((void *)0);
  ret->flags = 1;
  return ret;
}

c_fn void ASN1_OBJECT_free(ASN1_OBJECT * a) {
  if (a == ((void *)0))
    return;
  if (a->flags & 4) {
    CRYPTO_free((void *)a->sn, "crypto/asn1/a_object.c", 369);
    CRYPTO_free((void *)a->ln, "crypto/asn1/a_object.c", 370);
    a->sn = a->ln = ((void *)0);
  }
  if (a->flags & 8) {
    CRYPTO_free((void *)a->data, "crypto/asn1/a_object.c", 375);
    a->data = ((void *)0);
    a->length = 0;
  }
  if (a->flags & 1)
    CRYPTO_free(a, "crypto/asn1/a_object.c", 380);
}

c_fn ASN1_OBJECT * ASN1_OBJECT_create(int nid, unsigned char * data, int len, const char * sn, const char * ln) {
  ASN1_OBJECT o;
  o.sn = sn;
  o.ln = ln;
  o.data = data;
  o.nid = nid;
  o.length = len;
  o.flags = 1 | 4 | 8;
  return OBJ_dup(&o);
}

c_tu_end sourceTU

end OpenSSL.CryptoAsn1.AObject
