import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAsn1.XPkey

open C99

c_tu_begin sourceTU "crypto/asn1/x_pkey.c"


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

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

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

c_proto extern ASN1_OCTET_STRING * ASN1_OCTET_STRING_new(void);

c_proto extern void ASN1_OCTET_STRING_free(ASN1_OCTET_STRING * a);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_struct evp_cipher_info_st {
  const EVP_CIPHER * cipher;
  unsigned char iv[16];
};

c_typedef struct evp_cipher_info_st EVP_CIPHER_INFO;

c_proto void EVP_PKEY_free(EVP_PKEY * pkey);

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

c_proto extern X509_ALGOR * X509_ALGOR_new(void);

c_proto extern void X509_ALGOR_free(X509_ALGOR * a);

c_proto void X509_PKEY_free(X509_PKEY * a);

c_fn X509_PKEY * X509_PKEY_new(void) {
  X509_PKEY * ret = ((void *)0);
  ret = CRYPTO_zalloc((sizeof((*ret))), "crypto/asn1/x_pkey.c", 20);
  if (ret == ((void *)0))
    return ((void *)0);
  ret->enc_algor = X509_ALGOR_new();
  ret->enc_pkey = ASN1_OCTET_STRING_new();
  if (ret->enc_algor == ((void *)0) || ret->enc_pkey == ((void *)0)) {
    X509_PKEY_free(ret);
    (ERR_new(), ERR_set_debug("crypto/asn1/x_pkey.c", 28, __func__), ERR_set_error)((13), ((13 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  return ret;
}

c_fn void X509_PKEY_free(X509_PKEY * x) {
  if (x == ((void *)0))
    return;
  X509_ALGOR_free(x->enc_algor);
  ASN1_OCTET_STRING_free(x->enc_pkey);
  EVP_PKEY_free(x->dec_pkey);
  if (x->key_free)
    CRYPTO_free(x->key_data, "crypto/asn1/x_pkey.c", 44);
  CRYPTO_free(x, "crypto/asn1/x_pkey.c", 45);
}

c_tu_end sourceTU

end OpenSSL.CryptoAsn1.XPkey
