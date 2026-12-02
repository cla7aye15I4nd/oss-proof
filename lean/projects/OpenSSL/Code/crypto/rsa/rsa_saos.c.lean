import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoRsa.RsaSaos

open C99

c_tu_begin sourceTU "crypto/rsa/rsa_saos.c"


c_typedef unsigned long size_t;

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_OCTET_STRING;

c_fwd struct rsa_st;

c_typedef struct rsa_st RSA;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto extern void ASN1_OCTET_STRING_free(ASN1_OCTET_STRING * a);

c_proto extern ASN1_OCTET_STRING * d2i_ASN1_OCTET_STRING(ASN1_OCTET_STRING * * a, const unsigned char * * in, long len);

c_proto extern int i2d_ASN1_OCTET_STRING(const ASN1_OCTET_STRING * a, unsigned char * * out);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto extern int RSA_size(const RSA * rsa);

c_proto extern int RSA_private_encrypt(int flen, const unsigned char * from, unsigned char * to, RSA * rsa, int padding);

c_proto extern int RSA_public_decrypt(int flen, const unsigned char * from, unsigned char * to, RSA * rsa, int padding);

c_struct asn1_string_st {
  int length;
  int type;
  unsigned char * data;
  long flags;
};

c_fn int RSA_sign_ASN1_OCTET_STRING(int type, const unsigned char * m, unsigned int m_len, unsigned char * sigret, unsigned int * siglen, RSA * rsa) {
  ASN1_OCTET_STRING sig;
  int i;
  int j;
  int ret = 1;
  unsigned char * p;
  unsigned char * s;
  sig.type = 4;
  sig.length = m_len;
  sig.data = (unsigned char *)m;
  i = i2d_ASN1_OCTET_STRING(&sig, ((void *)0));
  j = RSA_size(rsa);
  if (i > (j - 11)) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_saos.c", 40, __func__), ERR_set_error)((4), (112), ((void *)0));
    return 0;
  }
  s = CRYPTO_malloc((unsigned int)j + 1, "crypto/rsa/rsa_saos.c", 43);
  if (s == ((void *)0))
    return 0;
  p = s;
  i2d_ASN1_OCTET_STRING(&sig, &p);
  i = RSA_private_encrypt(i, s, sigret, rsa, 1);
  if (i <= 0)
    ret = 0;
  else
    *siglen = i;
  CRYPTO_clear_free(s, (unsigned int)j + 1, "crypto/rsa/rsa_saos.c", 54);
  return ret;
}

c_fn int RSA_verify_ASN1_OCTET_STRING(int dtype, const unsigned char * m, unsigned int m_len, unsigned char * sigbuf, unsigned int siglen, RSA * rsa) {
  int i;
  int ret = 0;
  unsigned char * s;
  const unsigned char * p;
  ASN1_OCTET_STRING * sig = ((void *)0);
  if (siglen != (unsigned int)RSA_size(rsa)) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_saos.c", 69, __func__), ERR_set_error)((4), (119), ((void *)0));
    return 0;
  }
  s = CRYPTO_malloc((unsigned int)siglen, "crypto/rsa/rsa_saos.c", 73);
  if (s == ((void *)0))
    goto err;
  i = RSA_public_decrypt((int)siglen, sigbuf, s, rsa, 1);
  if (i <= 0)
    goto err;
  p = s;
  sig = d2i_ASN1_OCTET_STRING(((void *)0), &p, (long)i);
  if (sig == ((void *)0))
    goto err;
  if (((unsigned int)sig->length != m_len) || (memcmp(m, sig->data, m_len) != 0)) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_saos.c", 87, __func__), ERR_set_error)((4), (104), ((void *)0));
  } else {
    ret = 1;
  }
  err:
  ASN1_OCTET_STRING_free(sig);
  CRYPTO_clear_free(s, (unsigned int)siglen, "crypto/rsa/rsa_saos.c", 93);
  return ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoRsa.RsaSaos
