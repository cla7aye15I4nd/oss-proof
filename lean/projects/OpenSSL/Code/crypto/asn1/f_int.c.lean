import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAsn1.FInt

open C99

c_tu_begin sourceTU "crypto/asn1/f_int.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef __uint8_t uint8_t;

c_proto int ossl_ctype_check(int c, unsigned int mask);

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_STRING;

c_typedef struct asn1_string_st ASN1_INTEGER;

c_typedef struct asn1_string_st ASN1_ENUMERATED;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_proto int OPENSSL_hexchar2int(unsigned char c);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void * CRYPTO_clear_realloc(void * addr, size_t old_num, size_t num, const char * file, int line);

c_proto int BIO_gets(BIO * bp, char * buf, int size);

c_proto int BIO_write(BIO * b, const void * data, int dlen);

c_proto int i2a_ASN1_INTEGER(BIO * bp, const ASN1_INTEGER * a);

c_proto void ASN1_STRING_set0(ASN1_STRING * str, void * data, int len);

c_proto int a2i_ASN1_INTEGER(BIO * bp, ASN1_INTEGER * bs, char * buf, int size);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto size_t ossl_to_hex(char * buf, uint8_t n);

c_struct asn1_string_st {
  int length;
  int type;
  unsigned char * data;
  long flags;
};

c_fn int i2a_ASN1_INTEGER(BIO * bp, const ASN1_INTEGER * a) {
  int i;
  int n = 0;
  char buf[2];
  if (a == ((void *)0))
    return 0;
  if (a->type & 256) {
    if (BIO_write(bp, "-", 1) != 1)
      goto err;
    n = 1;
  }
  if (a->length == 0) {
    if (BIO_write(bp, "00", 2) != 2)
      goto err;
    n += 2;
  } else {
    for (i = 0; i < a->length; i++) {
      if ((i != 0) && (i % 35 == 0)) {
        if (BIO_write(bp, "\\\x0a", 2) != 2)
          goto err;
        n += 2;
      }
      ossl_to_hex(buf, a->data[i]);
      if (BIO_write(bp, buf, 2) != 2)
        goto err;
      n += 2;
    }
  }
  return n;
  err:
  return -1;
}

c_fn int a2i_ASN1_INTEGER(BIO * bp, ASN1_INTEGER * bs, char * buf, int size) {
  int i;
  int j;
  int k;
  int m;
  int n;
  int again;
  int bufsize;
  unsigned char * s = ((void *)0);
  unsigned char * sp;
  unsigned char * bufp;
  int num = 0;
  int slen = 0;
  int first = 1;
  bs->type = 2;
  bufsize = BIO_gets(bp, buf, size);
  for (; ; ) {
    if (bufsize < 1)
      goto err;
    i = bufsize;
    if (buf[i - 1] == '\x0a')
      buf[.-i] = '\x00';
    if (i == 0)
      goto err;
    if (buf[i - 1] == '\x0d')
      buf[.-i] = '\x00';
    if (i == 0)
      goto err;
    again = (buf[i - 1] == '\x5c');
    for (j = 0; j < i; j++) {
      if (!(ossl_ctype_check((buf[j]), 16))) {
        i = j;
        break;
      }
    }
    buf[i] = '\x00';
    if (i < 2)
      goto err;
    bufp = (unsigned char *)buf;
    if (first) {
      first = 0;
      if ((bufp[0] == '0') && (bufp[1] == '0')) {
        bufp += 2;
        i -= 2;
      }
    }
    k = 0;
    i -= again;
    if (i % 2 != 0) {
      (ERR_new(), ERR_set_debug("crypto/asn1/f_int.c", 102, __func__), ERR_set_error)((13), (145), ((void *)0));
      CRYPTO_free(s, "crypto/asn1/f_int.c", 103);
      return 0;
    }
    i /= 2;
    if (num + i > slen) {
      sp = CRYPTO_clear_realloc(s, slen, num + i * 2, "crypto/asn1/f_int.c", 108);
      if (sp == ((void *)0)) {
        CRYPTO_free(s, "crypto/asn1/f_int.c", 110);
        return 0;
      }
      s = sp;
      slen = num + i * 2;
    }
    for (j = 0; j < i; j++, k += 2) {
      for (n = 0; n < 2; n++) {
        m = OPENSSL_hexchar2int(bufp[k + n]);
        if (m < 0) {
          (ERR_new(), ERR_set_debug("crypto/asn1/f_int.c", 120, __func__), ERR_set_error)((13), (141), ((void *)0));
          goto err;
        }
        s[num + j] <<= 4;
        s[num + j] |= m;
      }
    }
    num += i;
    if (again)
      bufsize = BIO_gets(bp, buf, size);
    else
      break;
  }
  ASN1_STRING_set0(bs, s, num);
  return 1;
  err:
  (ERR_new(), ERR_set_debug("crypto/asn1/f_int.c", 136, __func__), ERR_set_error)((13), (150), ((void *)0));
  CRYPTO_free(s, "crypto/asn1/f_int.c", 137);
  return 0;
}

c_fn int i2a_ASN1_ENUMERATED(BIO * bp, const ASN1_ENUMERATED * a) {
  return i2a_ASN1_INTEGER(bp, a);
}

c_fn int a2i_ASN1_ENUMERATED(BIO * bp, ASN1_ENUMERATED * bs, char * buf, int size) {
  int rv = a2i_ASN1_INTEGER(bp, bs, buf, size);
  if (rv == 1)
    bs->type = 2 | (bs->type & 256);
  return rv;
}

c_tu_end sourceTU

end OpenSSL.CryptoAsn1.FInt
