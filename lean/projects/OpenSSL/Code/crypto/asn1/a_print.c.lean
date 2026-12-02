import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAsn1.APrint

open C99

c_tu_begin sourceTU "crypto/asn1/a_print.c"


c_typedef unsigned long size_t;

c_proto int ossl_ctype_check(int c, unsigned int mask);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_UNIVERSALSTRING;

c_typedef struct asn1_string_st ASN1_STRING;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_proto int BIO_write(BIO * b, const void * data, int dlen);

c_struct asn1_string_st {
  int length;
  int type;
  unsigned char * data;
  long flags;
};

c_fn static int printable_type(const unsigned char * s, size_t len) {
  int ia5 = 0;
  int t61 = 0;
  size_t i;
  for (i = 0; i < len; i++) {
    int c = s[i];
    if (!(ossl_ctype_check((c), 2048)))
      ia5 = 1;
    if (!(((c) & ~127) == 0))
      t61 = 1;
  }
  if (t61)
    return 20;
  if (ia5)
    return 22;
  return 19;
}

c_fn int ASN1_PRINTABLE_type(const unsigned char * s, int len) {
  if (s == ((void *)0))
    return 19;
  if (len < 0)
    len = (int)strlen((const char *)s);
  return printable_type(s, (size_t)len);
}

c_fn int ASN1_UNIVERSALSTRING_to_string(ASN1_UNIVERSALSTRING * s) {
  int i;
  unsigned char * p;
  if (s->type != 28)
    return 0;
  if (s->length < 0 || (s->length % 4) != 0)
    return 0;
  p = s->data;
  for (i = 0; i < s->length; i += 4) {
    if ((p[0] != '\x00') || (p[1] != '\x00') || (p[2] != '\x00'))
      break;
    else
      p += 4;
  }
  if (i < s->length)
    return 0;
  p = s->data;
  for (i = 3; i < s->length; i += 4) {
    *(p++) = s->data[i];
  }
  if (s->length > 0)
    *p = '\x00';
  s->length /= 4;
  s->type = printable_type(s->data, (size_t)s->length);
  return 1;
}

c_fn int ASN1_STRING_print(BIO * bp, const ASN1_STRING * v) {
  int i;
  int n;
  char buf[80];
  const char * p;
  if (v == ((void *)0))
    return 0;
  n = 0;
  p = (const char *)v->data;
  for (i = 0; i < v->length; i++) {
    if ((p[i] > '~') || ((p[i] < ' ') && (p[i] != '\x0a') && (p[i] != '\x0d')))
      buf[n] = '.';
    else
      buf[n] = p[i];
    n++;
    if (n >= 80) {
      if (BIO_write(bp, buf, n) <= 0)
        return 0;
      n = 0;
    }
  }
  if (n > 0)
    if (BIO_write(bp, buf, n) <= 0)
      return 0;
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoAsn1.APrint
