import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.X509spki

open C99

c_tu_begin sourceTU "crypto/x509/x509spki.c"


c_typedef unsigned long size_t;

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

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

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct X509_pubkey_st;

c_typedef struct X509_pubkey_st X509_PUBKEY;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_malloc_array(size_t, size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc_array(size_t num, size_t size, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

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

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int EVP_EncodeBlock(unsigned char * t, const unsigned char * f, int n);

c_proto int EVP_DecodeBlock(unsigned char * t, const unsigned char * f, int n);

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_struct Netscape_spkac_st {
  X509_PUBKEY * pubkey;
  ASN1_IA5STRING * challenge;
};

c_typedef struct Netscape_spkac_st NETSCAPE_SPKAC;

c_struct Netscape_spki_st {
  NETSCAPE_SPKAC * spkac;
  X509_ALGOR sig_algor;
  ASN1_BIT_STRING * signature;
};

c_typedef struct Netscape_spki_st NETSCAPE_SPKI;

c_proto int X509_PUBKEY_set(X509_PUBKEY * * x, EVP_PKEY * pkey);

c_proto EVP_PKEY * X509_PUBKEY_get(const X509_PUBKEY * key);

c_proto extern NETSCAPE_SPKI * d2i_NETSCAPE_SPKI(NETSCAPE_SPKI * * a, const unsigned char * * in, long len);

c_proto extern int i2d_NETSCAPE_SPKI(const NETSCAPE_SPKI * a, unsigned char * * out);

c_fn int NETSCAPE_SPKI_set_pubkey(NETSCAPE_SPKI * x, EVP_PKEY * pkey) {
  if ((x == ((void *)0)) || (x->spkac == ((void *)0)))
    return 0;
  return X509_PUBKEY_set(&(x->spkac->pubkey), pkey);
}

c_fn EVP_PKEY * NETSCAPE_SPKI_get_pubkey(NETSCAPE_SPKI * x) {
  if ((x == ((void *)0)) || (x->spkac == ((void *)0)))
    return ((void *)0);
  return X509_PUBKEY_get(x->spkac->pubkey);
}

c_fn NETSCAPE_SPKI * NETSCAPE_SPKI_b64_decode(const char * str, int len) {
  unsigned char * spki_der;
  const unsigned char * p;
  int spki_len;
  NETSCAPE_SPKI * spki;
  if (len <= 0)
    len = (int)strlen(str);
  if ((spki_der = CRYPTO_malloc(len + 1, "crypto/x509/x509spki.c", 38)) == ((void *)0))
    return ((void *)0);
  spki_len = EVP_DecodeBlock(spki_der, (const unsigned char *)str, len);
  if (spki_len < 0) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509spki.c", 42, __func__), ERR_set_error)((11), (118), ((void *)0));
    CRYPTO_free(spki_der, "crypto/x509/x509spki.c", 43);
    return ((void *)0);
  }
  p = spki_der;
  spki = d2i_NETSCAPE_SPKI(((void *)0), &p, spki_len);
  CRYPTO_free(spki_der, "crypto/x509/x509spki.c", 48);
  return spki;
}

c_fn char * NETSCAPE_SPKI_b64_encode(NETSCAPE_SPKI * spki) {
  unsigned char * der_spki;
  unsigned char * p;
  char * b64_str;
  int der_len;
  der_len = i2d_NETSCAPE_SPKI(spki, ((void *)0));
  if (der_len <= 0)
    return ((void *)0);
  der_spki = CRYPTO_malloc(der_len, "crypto/x509/x509spki.c", 63);
  b64_str = CRYPTO_malloc_array(der_len, 2, "crypto/x509/x509spki.c", 64);
  if (der_spki == ((void *)0) || b64_str == ((void *)0)) {
    CRYPTO_free(der_spki, "crypto/x509/x509spki.c", 66);
    CRYPTO_free(b64_str, "crypto/x509/x509spki.c", 67);
    return ((void *)0);
  }
  p = der_spki;
  i2d_NETSCAPE_SPKI(spki, &p);
  EVP_EncodeBlock((unsigned char *)b64_str, der_spki, der_len);
  CRYPTO_free(der_spki, "crypto/x509/x509spki.c", 73);
  return b64_str;
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.X509spki
