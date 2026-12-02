import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAsn1.TPkey

open C99

c_tu_begin sourceTU "crypto/asn1/t_pkey.c"


c_typedef unsigned long size_t;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto int BIO_write(BIO * b, const void * data, int dlen);

c_proto int BIO_puts(BIO * bp, const char * buf);

c_proto int BIO_indent(BIO * b, int indent, int max);

c_proto int BIO_printf(BIO * bio, const char * format, ...);

c_typedef unsigned long BN_ULONG;

c_proto int BN_is_zero(const BIGNUM * a);

c_proto int BN_num_bits(const BIGNUM * a);

c_proto int BN_bn2bin(const BIGNUM * a, unsigned char * to);

c_proto int BN_is_negative(const BIGNUM * b);

c_proto int ASN1_buf_print(BIO * bp, const unsigned char * buf, size_t buflen, int off);

c_proto BN_ULONG * bn_get_words(const BIGNUM * a);

c_fn int ASN1_buf_print(BIO * bp, const unsigned char * buf, size_t buflen, int indent) {
  size_t i;
  for (i = 0; i < buflen; i++) {
    if ((i % 16) == 0) {
      if (i > 0 && BIO_puts(bp, "\x0a") <= 0)
        return 0;
      if (!BIO_indent(bp, indent, 128))
        return 0;
    }
    if (BIO_printf(bp, "%02x%s", buf[i], (i == buflen - 1) ? "" : ":") <= 0)
      return 0;
  }
  if (BIO_write(bp, "\x0a", 1) <= 0)
    return 0;
  return 1;
}

c_fn int ASN1_bn_print(BIO * bp, const char * number, const BIGNUM * num, unsigned char * ign, int indent) {
  int n;
  int rv = 0;
  const char * neg;
  unsigned char * buf = ((void *)0);
  int buflen;
  if (num == ((void *)0))
    return 1;
  neg = BN_is_negative(num) ? "-" : "";
  if (!BIO_indent(bp, indent, 128))
    return 0;
  if (BN_is_zero(num)) {
    if (BIO_printf(bp, "%s 0\x0a", number) <= 0)
      return 0;
    return 1;
  }
  if (((BN_num_bits(num) + 7) / 8) <= 8) {
    if (BIO_printf(bp, "%s %s%lu (%s0x%lx)\x0a", number, neg, (unsigned long)bn_get_words(num)[0], neg, (unsigned long)bn_get_words(num)[0]) <= 0)
      return 0;
    return 1;
  }
  buflen = ((BN_num_bits(num) + 7) / 8);
  buf = CRYPTO_malloc(buflen, "crypto/asn1/t_pkey.c", 75);
  if (buf == ((void *)0))
    goto err;
  if (BIO_printf(bp, "%s%s\x0a", number, (neg[0] == '-') ? " (Negative)" : "") <= 0)
    goto err;
  n = BN_bn2bin(num, buf);
  if (ASN1_buf_print(bp, buf, n, indent + 4) == 0)
    goto err;
  rv = 1;
  err:
  CRYPTO_clear_free(buf, buflen, "crypto/asn1/t_pkey.c", 88);
  return rv;
}

c_tu_end sourceTU

end OpenSSL.CryptoAsn1.TPkey
