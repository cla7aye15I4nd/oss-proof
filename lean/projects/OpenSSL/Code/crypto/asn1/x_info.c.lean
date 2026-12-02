import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAsn1.XInfo

open C99

c_tu_begin sourceTU "crypto/asn1/x_info.c"


c_typedef unsigned long size_t;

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

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct x509_st;

c_typedef struct x509_st X509;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct X509_crl_st;

c_typedef struct X509_crl_st X509_CRL;

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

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

c_struct evp_cipher_info_st {
  const EVP_CIPHER * cipher;
  unsigned char iv[16];
};

c_typedef struct evp_cipher_info_st EVP_CIPHER_INFO;

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_struct private_key_st {
  int version;
  X509_ALGOR * enc_algor;
  ASN1_OCTET_STRING * enc_pkey;
  EVP_PKEY * dec_pkey;
  int key_length;
  char * key_data;
  int key_free;
  EVP_CIPHER_INFO cipher;
};

c_typedef struct private_key_st X509_PKEY;

c_struct X509_info_st {
  X509 * x509;
  X509_CRL * crl;
  X509_PKEY * x_pkey;
  EVP_CIPHER_INFO enc_cipher;
  int enc_len;
  char * enc_data;
};

c_typedef struct X509_info_st X509_INFO;

c_proto extern void X509_free(X509 * a);

c_proto extern void X509_CRL_free(X509_CRL * a);

c_proto void X509_PKEY_free(X509_PKEY * a);

c_fn X509_INFO * X509_INFO_new(void) {
  X509_INFO * ret;
  ret = CRYPTO_zalloc((sizeof((*ret))), "crypto/asn1/x_info.c", 20);
  if (ret == ((void *)0))
    return ((void *)0);
  return ret;
}

c_fn void X509_INFO_free(X509_INFO * x) {
  if (x == ((void *)0))
    return;
  X509_free(x->x509);
  X509_CRL_free(x->crl);
  X509_PKEY_free(x->x_pkey);
  CRYPTO_free(x->enc_data, "crypto/asn1/x_info.c", 35);
  CRYPTO_free(x, "crypto/asn1/x_info.c", 36);
}

c_tu_end sourceTU

end OpenSSL.CryptoAsn1.XInfo
